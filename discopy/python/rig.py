# -*- coding: utf-8 -*-

"""
The rig category of Python functions on sums of products, with the product
of tuples as tensor ``@`` and the disjoint union as sum ``|``.

An object is a :class:`Ty`, a sum of rows, each row a product of Python
types, i.e. a :class:`function.Ty <discopy.python.function.Ty>`. A function
on ``dom`` is called on the values of one row of ``dom`` followed by its
tag, the index of the row, which is left out when ``dom`` has a single row.
It returns the values of a row of ``cod``, a single value bare, in a pair
with its tag when ``cod`` has several rows.

The sum is checked in the :class:`Additive` view, where it is the tensor.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Function
    Additive
    Reindexing

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        exp
"""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Callable
from dataclasses import dataclass
from itertools import accumulate, product
from typing import Self, get_origin

from discopy import abc, messages
from discopy.abc import (
    AdditiveComarkov, AdditiveTraced, CartesianCategory,
    ClosedMarkovCategory, NearSemiring, ResiduatedMonoid, RigCategory,
    TracedCategory)
from discopy.monoidal import List
from discopy.testable import Extensional, values
from discopy.utils import (
    AxiomError, category, factory_name, tuplify,
    untuplify)
from discopy.python import finset, function
from discopy.python.function import check

Row = function.Ty
""" A product of Python types, i.e. a list of them. """


class Ty(List[Row], NearSemiring, ResiduatedMonoid):
    """
    A sum of products of Python types, i.e. a list of rows: ``@`` is the
    product, which distributes the rows in lexicographic order, and ``|``
    the sum, which concatenates them. ``Ty(int, str)`` is the one row
    int × str and ``Ty(int) | Ty(str)`` the sum int + str, and ``<<`` and
    ``>>`` the exponential, see :func:`exp`.

    Parameters:
        types : The types of the one row of the sum.

    Example
    -------
    >>> X = Ty(int, str)
    >>> assert X == Ty(int) @ Ty(str) and len(X) == 2 and X[1:] == Ty(str)
    >>> (Ty(int) | Ty(str)) @ Ty(bool)
    python.rig.Ty(int, bool) | python.rig.Ty(str, bool)
    >>> assert Ty() == Ty.from_rows(Row()) and not Ty.zero().inside
    """
    def __init__(self, *types: type):
        super().__init__(Row(*types))

    @classmethod
    def from_rows(cls, *rows: Row) -> Ty:
        """
        The sum of the given rows.

        >>> assert Ty.from_rows(Row(int), Row(str)) == Ty(int) | Ty(str)
        """
        result = cls.zero()
        result.inside = tuple(rows)
        return result

    @property
    def row(self) -> Row:
        """
        The row of a sum of one row.

        >>> (Ty(int) | Ty(str)).row
        Traceback (most recent call last):
        ...
        ValueError: Expected one row, got python.rig.Ty(int) | \
python.rig.Ty(str).
        """
        if len(self.inside) != 1:
            raise ValueError(messages.NOT_ONE_ROW.format(self))
        return self.inside[0]

    def tensor(self, *others: Ty) -> Ty:
        if not all(isinstance(other, type(self)) for other in others):
            return NotImplemented  # This allows whiskering on the left.
        rows = self.inside
        for other in others:
            rows = tuple(x @ y for x in rows for y in other.inside)
        return self.from_rows(*rows)

    def oplus(self, *others: Ty) -> Ty:
        """
        The sum of sums, their rows concatenated.

        >>> assert (Ty(int) | Ty(str)).summands == (Ty(int), Ty(str))
        """
        return self.from_rows(
            *self.inside, *(row for other in others for row in other.inside))

    @classmethod
    def zero(cls) -> Ty:
        """ The sum of no row. """
        result = object.__new__(cls)
        result.inside = ()
        return result

    @property
    def summands(self) -> tuple[Ty, ...]:
        return tuple(self.from_rows(row) for row in self.inside)

    def __len__(self) -> int:
        return len(self.row)

    def __bool__(self) -> bool:
        return any(len(row) for row in self.inside)

    def __getitem__(self, key: int | slice) -> Ty:
        types = self.row.inside[key]
        return type(self)(*types) if isinstance(key, slice)\
            else type(self)(types)

    def over(self, other: Ty) -> Ty:
        """
        The exponential ``self << other``, functions from ``other`` to
        ``self``, see :func:`exp`.

        >>> assert Ty(int) << Ty() == Ty(int) == Ty() >> Ty(int)
        """
        return exp(self, other)

    under = over

    def factor(self, other: Ty, left: bool = False) -> Ty:
        """
        The sum ``x`` such that ``x @ other == self``, or ``other @ x ==
        self`` when ``left``.

        Parameters:
            other : The factor to take out.
            left : Whether ``other`` is on the left.

        Raises:
            ValueError : When there is no such sum.

        >>> X, M = Ty(int) | Ty(str), Ty(bool) | Ty()
        >>> assert (X @ M).factor(M) == X == (M @ X).factor(M, left=True)
        """
        k = len(other.inside)
        if k:
            size = len(other.inside[0])
            rows = self.inside[:len(self.inside) // k] if left\
                else self.inside[::k]
            result = self.from_rows(*(Row(*(
                row.inside[size:] if left
                else row.inside[:len(row) - size])) for row in rows))
            if (other @ result if left else result @ other) == self:
                return result
        raise ValueError(messages.NOT_FACTOR.format(other, self))

    @classmethod
    def cast(cls, atoms) -> Ty:
        """
        A sum, from a row, a tuple of types or a single type, each a
        product.

        >>> assert Ty.cast(Row(int, str)) == Ty.cast((int, str))
        """
        if isinstance(atoms, cls):
            return atoms
        if isinstance(atoms, Row):
            return cls(*atoms.inside)
        return cls(*atoms) if isinstance(atoms, tuple) else cls(atoms)

    def __repr__(self) -> str:
        name = factory_name(type(self))
        if not self.inside:
            return f"{name}.zero()"
        return " | ".join(
            f"{name}({', '.join(map(Row.generator_repr, row.inside))})"
            for row in self.inside)

    __str__ = __repr__

    @classmethod
    def strategy(cls, dom=None, cod=None):
        """
        Generate sums of at most two rows, each of at most two types,
        ``bool`` or ``None``, whose values :func:`testable.values` lists in
        full.

        >>> assert len(Ty.strategy().example().inside) <= 2
        """
        from hypothesis import strategies as st
        if (dom, cod) != (None, None):
            raise ValueError("A sum has a single object, None.")
        rows = st.lists(st.sampled_from((bool, type(None))), max_size=2)
        return st.lists(rows, max_size=2).map(
            lambda rows: cls.from_rows(*(Row(*row) for row in rows)))

    @classmethod
    def generator_strategy(cls):
        """
        Generate the sums of one row of one type, ``bool`` or ``None``.

        >>> assert len(Ty.generator_strategy().example().inside) == 1
        """
        from hypothesis import strategies as st
        return st.sampled_from((bool, type(None))).map(cls)

    def split(self, args: tuple) -> tuple[tuple, int]:
        """
        The values and the tag of the arguments of a function on ``self``.

        >>> assert Ty(int).split((1, )) == ((1, ), 0)
        >>> assert (Ty(int) | Ty(str)).split(("a", 1)) == (("a", ), 1)
        """
        return (args, 0) if len(self.inside) == 1\
            else (args[:-1], args[-1])

    def join(self, xs: tuple, tag: int) -> tuple:
        """
        The arguments of a function on ``self``, inverse to :meth:`split`.

        >>> assert (Ty(int) | Ty(str)).join(("a", ), 1) == ("a", 1)
        """
        return xs if len(self.inside) == 1 else (*xs, tag)

    def wrap(self, xs: tuple, tag: int):
        """
        The result of a function into ``self``.

        >>> assert Ty(int).wrap((1, ), 0) == 1
        >>> X = Ty(int) | Ty(str, str)
        >>> assert X.wrap(("a", "b"), 1) == (("a", "b"), 1)
        """
        return untuplify(xs) if len(self.inside) == 1\
            else (untuplify(xs), tag)

    def unwrap(self, result) -> tuple[tuple, int]:
        """
        The values and the tag of the result of a function into ``self``,
        inverse to :meth:`wrap`.

        >>> X = Ty(int) | Ty(str, str)
        >>> assert X.unwrap((("a", "b"), 1)) == (("a", "b"), 1)
        """
        obj, tag = (result, 0) if len(self.inside) == 1 else result
        return tuplify(obj, len(self.inside[tag])), tag


def exp(base: Ty, exponent: Ty) -> Ty:
    """
    The exponential of a sum of products of Python types by another, i.e.
    the type of the functions from ``exponent`` to ``base``: the base
    itself when the exponent is the unit ``Ty()``, a ``Callable`` from
    types to a tuple of types between rows, from sum to sum otherwise.

    Parameters:
        base : The base types.
        exponent : The exponent types.

    >>> exp(Ty(int), Ty(str, str))
    python.rig.Ty(collections.abc.Callable[[str, str], tuple[int]])
    >>> assert exp(Ty(int), Ty()) == Ty(int)
    >>> assert exponential(exp(Ty(int), Ty(str) | Ty()).row.inside[0]) == (
    ...     Ty(int), Ty(str) | Ty())
    """
    base, exponent = map(Ty.cast, (base, exponent))
    if exponent == Ty():
        return base
    if len(base.inside) == len(exponent.inside) == 1:
        return Ty(Callable[
            list(exponent.row.inside),  # ty: ignore[invalid-type-form]
            tuple[base.row.inside]])  # ty: ignore[invalid-type-form]
    return Ty(Callable[[exponent], base])  # ty: ignore[invalid-type-form]


def exponential(typ) -> tuple[Ty, Ty] | None:
    """
    The base and the exponent of a type built by :func:`exp`, or ``None``
    for any other type.

    Parameters:
        typ : The type, e.g. ``Callable[[int], tuple[str]]``.

    >>> assert exponential(exp(Ty(int), Ty(str)).row.inside[0]) == (
    ...     Ty(int), Ty(str))
    >>> assert exponential(int) is None
    """
    if get_origin(typ) is not Callable:
        return None
    *exponent, base = typ.__args__
    if isinstance(base, Ty):
        return base, exponent[0]
    if get_origin(base) is not tuple:
        return None
    return Ty(*base.__args__), Ty(*exponent)


class Divergence(ValueError):
    """
    A trace with no fixed point to reach: its iterates cycle, or its memory
    has no value to start from.

    >>> Function(lambda x: not x, bool, bool).fix()()
    Traceback (most recent call last):
    ...
    discopy.python.rig.Divergence: No fixed point from ((False,), 0): \
the iterates cycle every 2 steps.
    """


def fixed_point[T](step: Callable[[T], T], seed: T) -> T:
    """
    The fixed point of ``step`` reached by iterating it from ``seed``,
    found by Brent's cycle detection, which compares iterates for equality
    and never hashes them. It stops on every finite type; on an infinite one
    it runs as long as the iterates neither repeat nor stop.

    Parameters:
        step : The function to iterate.
        seed : The first iterate.

    Raises:
        Divergence : When the iterates cycle with no fixed point.

    >>> assert fixed_point(lambda n: min(n + 1, 5), 0) == 5
    """
    power = length = 1
    tortoise, hare = seed, step(seed)
    while tortoise != hare:
        if power == length:
            tortoise, power, length = hare, 2 * power, 0
        hare = step(hare)
        length += 1
    if length > 1:
        raise Divergence(messages.NO_FIXED_POINT.format(seed, length))
    return hare


@dataclass(frozen=True)
class Reindexing:
    """
    The callable inside a function that moves values without looking at
    them: the values of the row ``tag`` of ``dom`` go to the row
    ``phi[tag]`` of ``cod``, whose value ``i`` is the value ``psi[tag][i]``
    of the input. Every swap, permutation, merge, copy and discard and the
    distributor is one, see :meth:`Function.reindex`.

    Parameters:
        phi : The row of ``cod`` of each row of ``dom``.
        psi : For each row of ``dom``, the input of each output value.
        dom : The domain.
        cod : The codomain.

    Example
    -------
    >>> f = Reindexing((1, 0), ((1, 0), ()), Ty(int, str) | Ty(),
    ...                Ty() | Ty(str, int))
    >>> assert f(1, "a", 0) == (("a", 1), 1) and f(1) == ((), 0)
    >>> assert f.inverse()("a", 1, 1) == ((1, "a"), 0)
    """
    phi: tuple[int, ...]
    psi: tuple[tuple[int, ...], ...]
    dom: Ty
    cod: Ty

    def __call__(self, *args):
        xs, tag = self.dom.split(args)
        return self.cod.wrap(
            tuple(xs[i] for i in self.psi[tag]), self.phi[tag])

    def inverse(self) -> Reindexing:
        """
        The reindexing by the inverse bijections.

        Raises:
            ValueError : When ``phi`` or a ``psi[tag]`` is no bijection.
        """
        n = len(self.cod.inside)
        bijective = sorted(self.phi) == list(range(n)) and all(
            sorted(psi) == list(range(len(self.dom.inside[tag])))
            for tag, psi in enumerate(self.psi))
        if not bijective:
            raise ValueError(messages.ONLY_BIJECTION_INVERSE)
        phi = n * [0]
        psi: list[tuple[int, ...]] = n * [()]
        for tag, (target, row) in enumerate(zip(self.phi, self.psi)):
            phi[target] = tag
            psi[target] = tuple(row.index(i) for i in range(len(row)))
        return Reindexing(tuple(phi), tuple(psi), self.cod, self.dom)


@category
class Function(function.Function, RigCategory, ClosedMarkovCategory,
               CartesianCategory, TracedCategory):
    """
    Python functions on sums of products: a rig category, a closed
    cartesian traced category for the product ``@`` and, in its
    :class:`Additive` view, a comarkov traced category for the sum ``|``.

    Parameters:
        inside : The callable Python object inside the function.
        dom : The domain of the function, i.e. its sum of input rows.
        cod : The codomain of the function, i.e. its sum of output rows.

    Example
    -------
    >>> add = Function(lambda x, y: x + y, (int, int), int)
    >>> assert (add @ add)(1, 2, 3, 4) == (3, 7)
    >>> assert Function.swap(int, str)(1, "a") == ("a", 1)
    >>> f, g = Function(lambda x: x + 1, int, int), Function(str, int, str)
    >>> assert (f | g)(1, 1) == ("1", 1) and (f | g).cod == Ty(int) | Ty(str)

    .. admonition:: Summary

        .. autosummary::

            tensor
            oplus
            reindex
            swap
            permutation
            copy
            discard
            ev
            curry
            uncurry
            fix
            trace
            oplus_swap
            merge
            oplus_trace
            distributor
            additive
    """
    ob = Ty

    joining = TracedCategory.joining.failing(messages.SEEDED_TRACE)
    trace_iteration_left = TracedCategory.trace_iteration_left.failing(
        messages.SEEDED_TRACE)
    trace_iteration_right = TracedCategory.trace_iteration_right.failing(
        messages.SEEDED_TRACE)
    trace_dinaturality_left = TracedCategory.trace_dinaturality_left\
        .failing(messages.SEEDED_TRACE)
    trace_dinaturality_right = TracedCategory.trace_dinaturality_right\
        .failing(messages.SEEDED_TRACE)

    @classmethod
    def id(cls, dom: Ty | type | tuple = ()) -> Self:
        """
        The identity, which moves no row and no value.

        >>> X = Ty(int, str) | Ty()
        >>> assert Function.id(X)(1, "a", 0) == ((1, "a"), 0)
        """
        dom = cls.ob.cast(dom)
        return cls.reindex(range(len(dom.inside)), dom, dom)

    @classmethod
    def arguments(cls, dom: Ty) -> tuple[tuple, ...]:
        """
        The arguments a function on ``dom`` is called with by an
        extensional equation: the values of a row, with its tag.

        >>> assert Function.arguments(Ty(bool) | Ty(type(None))) == (
        ...     (False, 0), (True, 0), (None, 1))
        """
        dom = cls.ob.cast(dom)
        return tuple(
            dom.join(xs, tag) for tag, row in enumerate(dom.inside)
            for xs in product(*map(cls.sample, row.inside)))

    @classmethod
    def sample(cls, typ) -> tuple:
        """
        The values of a type an extensional equation calls functions on:
        :func:`testable.values <discopy.testable.values>`, and for the
        exponential of ``base`` by ``exponent`` the constant functions, one
        for each argument of ``base``.

        >>> f, g = Function.sample(exp(Ty(bool), Ty(int)).row.inside[0])
        >>> assert (f(42), g(42)) == (False, True)
        """
        parts = exponential(typ)
        if parts is None:
            return values(typ)
        base, _ = parts

        def constant(point):
            return lambda *_: base.wrap(*base.split(point))
        return tuple(map(constant, cls.arguments(base)))

    @classmethod
    def graph(cls, term: Function) -> tuple:
        """
        The graph of a function on the arguments of its domain, in their
        order, which those of a function type do not show since they are
        functions themselves: for each, the tag and values of its output, a
        function among them replaced by its own graph, or ``None`` when the
        function diverges, see :class:`Divergence`.

        >>> f = Function(lambda x: lambda y: x, bool, exp(Ty(bool), Ty(bool)))
        >>> assert Function.graph(f) == (
        ...     (0, (((0, (False, )), (0, (False, ))), )),
        ...     (0, (((0, (True, )), (0, (True, ))), )))
        """
        def normal(x, typ):
            parts = exponential(typ)
            return x if parts is None else cls.graph(cls(x, *parts[::-1]))

        def point(args):
            try:
                xs, tag = term.cod.unwrap(term(*args))
            except Divergence:
                return None
            return tag, tuple(map(normal, xs, term.cod.inside[tag].inside))
        return tuple(map(point, cls.arguments(term.dom)))

    @classmethod
    def Equation(cls, *terms: Function) -> Extensional:
        """
        The equation of functions, compared by their :meth:`graph`.

        >>> f = Function(lambda x: lambda y: x and y, bool,
        ...              exp(Ty(bool), Ty(bool)))
        >>> g = Function(lambda x: lambda y: y and x, bool,
        ...              exp(Ty(bool), Ty(bool)))
        >>> assert Function.Equation(f, g)
        """
        return Extensional(*terms).modulo(cls.graph)

    def __call__(self, *args):
        if self.type_checking:
            xs, tag = self.dom.split(args)
            check(xs, self.dom.inside[tag])
        result = self.inside(*args)
        if self.type_checking:
            xs, tag = self.cod.unwrap(result)
            check(xs, self.cod.inside[tag], RuntimeError)
        return result

    def as_arguments(self, result) -> tuple:
        """
        The result as the arguments of the next function: its values,
        followed by its tag when the codomain has several rows.

        >>> f = Function(lambda x: ((x, x), 1), int, Ty(int) | Ty(int, int))
        >>> assert f.as_arguments(f(1)) == (1, 1, 1)
        """
        return self.cod.join(*self.cod.unwrap(result))

    def apply(self, xs: tuple, tag: int = 0) -> tuple[tuple, int]:
        """
        The values and the tag of the output on the values ``xs`` of the
        row ``tag``.

        >>> X = Ty(int) | Ty(int)
        >>> f = Function(lambda x, tag: (x, 1 - tag), X, X)
        >>> assert f.apply((42, ), 0) == ((42, ), 1)
        """
        return self.cod.unwrap(self(*self.dom.join(xs, tag)))

    def tensor(self, *others: Function) -> Self:
        """
        The product of ``n`` functions, called with ``@``: on the row
        ``(i, j)`` of ``self.dom @ other.dom``, ``self`` takes the values of
        row ``i`` and ``other`` the rest, and their outputs go to the row
        ``(k, l)`` of the codomain, see :meth:`Ty.tensor`.

        Parameters:
            others : The other functions to take the product with.

        Example
        -------
        >>> X = Ty(int) | Ty(int)
        >>> f = Function(lambda x, tag: (x, 1 - tag), X, X)
        >>> g = Function(lambda s: s + "!", str, str)
        >>> assert f.tensor(g)(1, "a", 1) == ((1, "a!"), 0)
        """
        if not others:
            return self
        f, g = self, others[0].tensor(*others[1:])
        dom, cod = f.dom @ g.dom, f.cod @ g.cod

        def inside(*args):
            xs, tag = dom.split(args)
            i, j = divmod(tag, len(g.dom.inside))
            n = len(f.dom.inside[i])
            (ys, k), (zs, l) = f.apply(xs[:n], i), g.apply(xs[n:], j)
            return cod.wrap(ys + zs, k * len(g.cod.inside) + l)
        return type(self)(inside, dom, cod)

    def oplus(self, *others: Function) -> Self:
        """
        The disjoint union of ``n`` functions, called with ``|``.

        Parameters:
            others : The other functions to take the disjoint union with.

        Example
        -------
        >>> f = Function(lambda x: -x, int, int)
        >>> assert f.oplus(f, f)(1, 2) == (-1, 2)
        """
        if not others:
            return self
        factors = (self, ) + others
        doms = [0, *accumulate(len(f.dom.inside) for f in factors)]
        cods = [0, *accumulate(len(f.cod.inside) for f in factors)]
        dom = self.dom.oplus(*(other.dom for other in others))
        cod = self.cod.oplus(*(other.cod for other in others))

        def inside(*args):
            xs, tag = dom.split(args)
            i = bisect_right(doms, tag) - 1
            ys, tag = factors[i].apply(xs, tag - doms[i])
            return cod.wrap(ys, tag + cods[i])
        return type(self)(inside, dom, cod)

    @classmethod
    def reindex(cls, phi, dom: Ty, cod: Ty, psi=None) -> Self:
        """
        The function that moves the values of the row ``tag`` of ``dom``
        to the row ``phi[tag]`` of ``cod``, whose value ``i`` is the value
        ``psi[tag][i]`` of the input, without looking at them, see
        :class:`Reindexing`.

        Parameters:
            phi : The row of ``cod`` of each row of ``dom``.
            dom : The domain.
            cod : The codomain.
            psi : For each row of ``dom``, the input of each output value,
                by default each value where it is.

        >>> f = Function.reindex((0, ), (int, str), (str, int), [(1, 0)])
        >>> assert f(1, "a") == ("a", 1)
        """
        dom, cod = map(cls.ob.cast, (dom, cod))
        psi = tuple(map(tuple, psi)) if psi is not None else tuple(
            tuple(range(len(row))) for row in dom.inside)
        return cls(Reindexing(tuple(phi), psi, dom, cod), dom, cod)

    def inverse(self) -> Self:
        """
        The inverse of a reindexing by bijections, e.g. a swap: a function
        is no dagger category, and only those remember their inverse.

        >>> assert Function.swap(int, str).inverse()("a", 1) == (1, "a")
        """
        if not isinstance(self.inside, Reindexing):
            raise ValueError(messages.ONLY_BIJECTION_INVERSE)
        return type(self)(self.inside.inverse(), self.cod, self.dom)

    @classmethod
    def permutation(cls, xs, doms) -> Self:
        """
        Permute the factors of a product, each a sum: the row of tags
        ``(t[0], ..., t[k])`` goes to the row of the tags ``t[xs[i]]``,
        whose values are those of each factor in turn.

        >>> f = Function.permutation([1, 2, 0], [int, (str, bool), float])
        >>> assert f(1, "a", True, 2.5) == ("a", True, 2.5, 1)
        """
        doms = list(map(cls.ob.cast, doms))
        xs = finset.Permutation(xs, len(doms))
        tags = [range(len(x.inside)) for x in doms]
        rows = {t: k for k, t in enumerate(product(*(tags[i] for i in xs)))}
        phi, psi = [], []
        for t in product(*tags):
            offsets = [0, *accumulate(
                len(x.inside[i]) for x, i in zip(doms, t))]
            phi.append(rows[tuple(t[i] for i in xs)])
            psi.append([
                j for i in xs for j in range(offsets[i], offsets[i + 1])])
        dom = cls.ob().tensor(*doms)
        return cls.reindex(
            phi, dom, cls.ob().tensor(*(doms[i] for i in xs)), psi)

    @classmethod
    def swap(cls, x: Ty, y: Ty) -> Self:
        """
        The symmetry of the product, from ``x @ y`` to ``y @ x``.

        Parameters:
            x : The sum on the left.
            y : The sum on the right.
        """
        return cls.permutation([1, 0], [x, y])

    @classmethod
    def copy(cls, x: Ty, n=2) -> Self:
        """
        The function for making :code:`n` copies of :code:`x`, the row of
        each copy that of ``x``.

        Parameters:
            x : The sum to copy.
            n : The number of copies.

        >>> assert Function.copy(Ty(int, str), 3)(1, "a") == 3 * (1, "a")
        """
        x = cls.ob.cast(x)
        k = len(x.inside)
        return cls.reindex(
            [t * sum(k ** i for i in range(n)) for t in range(k)], x, x ** n,
            [n * list(range(len(row))) for row in x.inside])

    @classmethod
    def ev(cls, base: Ty, exponent: Ty, left=True) -> Self:
        """
        The evaluation function,
        i.e. take a function and apply it to an argument.

        Parameters:
            base : The output type.
            exponent : The input type.
            left : Whether to take the function on the left or right.

        >>> X = Ty(int) | Ty(str)
        >>> f = Function.ev(Ty(int), X)
        >>> assert f(lambda x, tag: len(x) if tag else x, "ab", 1) == 2
        """
        base, exponent = map(cls.ob.cast, (base, exponent))
        if exponent == Ty():
            return cls.id(base)
        function = cls.exp(base, exponent)
        dom = function @ exponent if left else exponent @ function

        def inside(*args):
            xs, tag = dom.split(args)
            g, xs = (xs[0], xs[1:]) if left else (xs[-1], xs[:-1])
            return g(*exponent.join(xs, tag))
        return cls(inside, dom, base)

    def curry(self, n=None, left=True, *, dom=None, exponent=None) -> Self:
        """
        Currying, i.e. turn a function on ``dom @ exponent`` into a
        function from ``dom`` to the functions on ``exponent``, or on
        ``exponent @ dom`` when not ``left``. Currying the unit ``Ty()`` is
        the identity.

        Parameters:
            n : The number of types to curry, of a domain of one row.
            left : Whether to curry on the left or right.
            dom : The domain of the result.
            exponent : The sum to curry.

        Raises:
            ValueError : When ``n`` is negative or more than the domain has.

        Example
        -------
        >>> X = Ty(int) | Ty(str)
        >>> f = Function(lambda x, y, tag: x + (len(y) if tag else y),
        ...              Ty(int) @ X, int)
        >>> assert f.curry(exponent=X)(1)("ab", 1) == 3
        """
        if n is not None and (dom, exponent) != (None, None):
            raise TypeError(messages.CURRY_FORMS)
        if (dom, exponent) == (None, None):
            n = 1 if n is None else n
            if n < 0 or n > len(self.dom):
                raise ValueError(messages.NOT_SPLITTABLE.format(n, self.dom))
            exponent = self.dom[len(self.dom) - n:] if left\
                else self.dom[:n]
        try:
            exponent = self.dom.factor(self.ob.cast(dom), left)\
                if exponent is None else self.ob.cast(exponent)
            dom = self.dom.factor(exponent, not left) if dom is None\
                else self.ob.cast(dom)
        except ValueError as error:
            raise AxiomError(
                messages.NOT_CURRIABLE.format(self, exponent)) from error
        if self.dom != (dom @ exponent if left else exponent @ dom):
            raise AxiomError(messages.NOT_CURRIABLE.format(self, exponent))
        if exponent == Ty():
            return self
        m, k = len(dom.inside), len(exponent.inside)

        def inside(*args):
            xs, i = dom.split(args)

            def curried(*args):
                ys, j = exponent.split(args)
                return self(*self.dom.join(
                    xs + ys, i * k + j) if left else self.dom.join(
                    ys + xs, j * m + i))
            return curried
        return type(self)(inside, dom, self.exp(self.cod, exponent))

    def base_and_exponent(self, n: int, left: bool) -> tuple[Ty, Ty]:
        """
        The base and exponent that :meth:`uncurry` evaluates, read off the
        ``Callable`` type of the codomain, on either side.

        Parameters:
            n : The number of types to uncurry.
            left : Whether to uncurry on the left or right.

        Raises:
            ValueError : When the codomain is not one type built by
                :func:`exp`, or its exponent is a row of more than ``n``
                types.

        Example
        -------
        >>> f = Function(lambda x, y: x - y, (int, int), (int, ))
        >>> g = f.curry()
        >>> assert g.uncurry(0) is g
        >>> assert f.curry().uncurry()(5, 2) == 3
        >>> assert f.curry(left=False).uncurry(left=False)(5, 2) == 3
        """
        # pylint: disable=unused-argument  # an exponential has no side
        parts = exponential(self.cod.inside[0].inside[0]) if len(
            self.cod.inside) == 1 and len(self.cod) == 1 else None
        if parts is None:
            raise ValueError(messages.NOT_EXPONENTIAL.format(self, self.cod))
        base, exponent = parts
        if len(exponent.inside) == 1 and n < len(exponent):
            raise ValueError(messages.NOT_UNCURRIABLE.format(
                n, len(exponent), self.cod))
        return base, exponent

    def uncurry(self, n=1, left=True) -> Self:
        """
        Uncurry a function by composing it with :meth:`ev`, an exponent
        that is a sum of several rows in one step, see
        :meth:`~discopy.abc.ClosedMonoidalCategory.uncurry`.

        Parameters:
            n : The number of types to uncurry.
            left : Whether to uncurry on the left or right.

        >>> X = Ty(int) | Ty(str)
        >>> f = Function(lambda x, y, tag: x + (len(y) if tag else y),
        ...              Ty(int) @ X, int)
        >>> assert f.curry(dom=int).uncurry()(1, 2, 0) == 3
        """
        if not n:
            return self
        base, exponent = self.base_and_exponent(n, left)
        if len(exponent.inside) == 1:
            return ClosedMarkovCategory.uncurry(self, n, left)
        return self @ exponent >> self.ev(base, exponent) if left\
            else exponent @ self >> self.ev(base, exponent, False)

    def fix(self, n=1) -> Self:
        """
        The parameterised fixed point of a function ``f : A @ X -> X`` over
        the last ``n`` types ``X`` of its domain, i.e. ``fix(f) : A -> X``
        sends ``a`` to the fixed point of ``x -> f(a, x)`` reached by
        iteration from the default instance ``t()`` of each traced type
        ``t``, e.g. ``0`` for ``int``, see :func:`fixed_point`.

        Parameters:
            n : The number of types to take the fixed point over.

        Example
        -------
        The golden ratio is the fixed point of ``x -> 1 + x / (1 + x)``:

        >>> phi = Function(lambda x: 1 + x / (1 + x), float, float).fix()
        >>> assert phi() == (1 + 5 ** .5) / 2
        """
        if n < 0 or n > len(self.dom):
            raise ValueError(messages.NOT_SPLITTABLE.format(n, self.dom))
        if n == 0:
            return self
        traced = self.dom[len(self.dom) - n:]
        if self.cod != traced:
            raise AxiomError(messages.NOT_TRACEABLE.format(traced, self.cod))
        return (self >> self.copy(traced)).trace(
            dom=self.dom[:len(self.dom) - n], cod=traced, mem=traced)

    def trace(self, n=None, left=False, *, dom=None, cod=None, mem=None):
        """
        The multiplicative trace of a function ``f : dom @ mem -> cod @
        mem``, or ``mem @ dom -> mem @ cod`` when ``left``: it sends ``a``
        to the ``cod`` part of ``f(a, m)`` at the fixed point ``m`` of
        ``m -> f(a, m)``, reached from the default values of the first row
        of ``mem``, see :func:`fixed_point`. It is the trace of a cartesian
        category with a fixed-point operator, see `nLab
        <https://ncatlab.org/nlab/show/traced+monoidal+category>`_, but the
        fixed point depends on where the iteration starts, so the trace is
        not dinatural.

        Parameters:
            n : The number of types to trace over, of a codomain of one row.
            left : Whether to trace on the left.
            dom : The domain of the trace.
            cod : The codomain of the trace.
            mem : The sum to trace over.

        Example
        -------
        >>> f = Function(lambda x, y: (x + y, 1), (int, int), (int, int))
        >>> assert f.trace()(5) == f.trace(mem=int)(5) == 6
        >>> g = Function(lambda y, x: (1, x + y), (int, int), (int, int))
        >>> assert g.trace(left=True)(5) == 6
        >>> M = Ty(int) | Ty(str)
        >>> h = Function(lambda x, m, tag: ((x + len(m), m), 1) if tag
        ...              else ((x, str(x)), 1), Ty(int) @ M, Ty(int) @ M)
        >>> assert h.trace(mem=M)(42) == 44
        """
        if n is not None and (dom, cod, mem) != (None, None, None):
            raise TypeError(messages.FEEDBACK_FORMS)
        if n == 0:
            return self
        if (dom, cod, mem) == (None, None, None):
            n = 1 if n is None else n
            if not 0 <= n <= len(self.cod):
                raise ValueError(messages.NOT_SPLITTABLE.format(n, self.cod))
            mem = self.cod[:n] if left else self.cod[len(self.cod) - n:]
        dom, cod = (x if x is None else self.ob.cast(x) for x in (dom, cod))
        try:
            if mem is None:
                mem = self.dom.factor(dom, not left) if cod is None\
                    else self.cod.factor(cod, not left)
            mem = self.ob.cast(mem)
            dom = self.dom.factor(mem, left) if dom is None else dom
            cod = self.cod.factor(mem, left) if cod is None else cod
        except ValueError as error:
            raise AxiomError(
                messages.NOT_TRACEABLE.format(self, mem)) from error
        if (self.dom, self.cod) != ((mem @ dom, mem @ cod) if left
                                    else (dom @ mem, cod @ mem)):
            raise AxiomError(messages.NOT_TRACEABLE.format(self, mem))
        if mem == Ty():
            return self
        k, m, c = len(mem.inside), len(dom.inside), len(cod.inside)

        def inside(*args):
            xs, i = dom.split(args)

            def step(state):
                ms, j = state
                ys, tag = self.apply(
                    ms + xs, j * m + i) if left else self.apply(
                    xs + ms, i * k + j)
                l, t = divmod(tag, c) if left else divmod(tag, k)[::-1]
                size = len(mem.inside[l]) if left\
                    else len(ys) - len(mem.inside[l])
                (ms, ys) = (ys[:size], ys[size:])
                return ((ys, t), (ms, l)) if left else ((ms, t), (ys, l))
            if not k:
                raise Divergence(messages.NO_FIXED_POINT.format(args, 0))
            seed = tuple(typ() for typ in mem.inside[0].inside), 0
            (ys, t), _ = step(fixed_point(lambda s: step(s)[1], seed))
            return cod.wrap(ys, t)
        return type(self)(inside, dom, cod)

    exp = over = under = staticmethod(lambda x, y: exp(x, y))

    @classmethod
    def strategy(cls, *, dom=None, cod=None):
        """
        Generate tabled functions: each point of ``dom``, a row and a value
        for each of its types, goes to a point of ``cod`` drawn at random,
        rejecting a domain with points and a codomain with none.

        >>> f = Function.strategy(dom=Ty(bool), cod=Ty(bool)).example()
        >>> assert f(True) in (False, True)
        """
        from hypothesis import reject, strategies as st

        def points(x: Ty) -> list[tuple[int, tuple]]:
            return [(tag, xs) for tag, row in enumerate(x.inside)
                    for xs in product(*map(values, row.inside))]

        @st.composite
        def functions(draw):
            x, y = (draw(cls.ob.strategy()) if z is None else cls.ob.cast(z)
                    for z in (dom, cod))
            if points(x) and not points(y):
                return reject()
            table = {
                point: draw(st.sampled_from(points(y))) for point in points(x)}

            def inside(*args):
                xs, tag = x.split(args)
                tag, ys = table[(tag, tuple(xs))]
                return y.wrap(ys, tag)
            return cls(inside, x, y)
        return functions()

    @classmethod
    def oplus_swap(cls, x: Ty, y: Ty) -> Self:
        """
        The symmetry of the sum, from ``x | y`` to ``y | x``, which moves
        the tags.

        >>> f = Function.oplus_swap(int, str)
        >>> assert f(1, 0) == (1, 1) and f("a", 1) == ("a", 0)
        """
        x, y = map(cls.ob.cast, (x, y))
        m, n = len(x.inside), len(y.inside)
        return cls.reindex(
            [*range(n, n + m), *range(n)], x | y, y | x)

    @classmethod
    def merge(cls, x: Ty, n=2) -> Self:
        """
        Merge :code:`n` summands :code:`x` into one, i.e. forget the tag.

        Parameters:
            x : The sum to merge.
            n : The number of copies of it.

        >>> assert Function.merge(int, 3)(5, 2) == 5
        """
        x = cls.ob.cast(x)
        k = len(x.inside)
        return cls.reindex(
            [tag % k for tag in range(n * k)], x.zero().oplus(*n * [x]), x)

    def oplus_trace(self, n=1) -> Self:
        """
        The trace of the sum, i.e. a loop: an output on one of the last
        ``n`` rows goes back in on the same row of the domain, until it
        comes out on another, see :func:`fixed_point`.

        Parameters:
            n : The number of rows to trace over.

        >>> f = Function(lambda x, tag: (x, 1) if x < 5 else (x, 0),
        ...              Ty(int) | Ty(int), Ty(int) | Ty(int))
        >>> g = Function(lambda x: x + 1, int, int)
        >>> assert (f >> (Function.id(int) | g)).oplus_trace()(0) == 5
        """
        if n == 0:
            return self
        dom = self.dom.from_rows(*self.dom.inside[:-n])
        cod = self.cod.from_rows(*self.cod.inside[:-n])
        m, k = len(dom.inside), len(cod.inside)

        def step(state):
            xs, tag = state
            return state if tag < k else self.apply(xs, tag - k + m)

        def inside(*args):
            xs, tag = fixed_point(step, self.apply(*dom.split(args)))
            if tag >= k:
                raise Divergence(messages.NO_FIXED_POINT.format(args, 1))
            return cod.wrap(xs, tag)
        return type(self)(inside, dom, cod)

    @classmethod
    def distributor(cls, x: Ty, y: Ty, z: Ty) -> Self:
        """
        The left distributor from ``x @ (y | z)`` to ``x @ y | x @ z``,
        which moves rows and no value.

        >>> f = Function.distributor(Ty(int) | Ty(str), bool, float)
        >>> assert f(1, 2.5, 1) == ((1, 2.5), 2)
        """
        x, y, z = map(cls.ob.cast, (x, y, z))
        phi = finset.Function.distributor(
            len(x.inside), len(y.inside), len(z.inside))
        return cls.reindex(phi, x @ (y | z), (x @ y) | (x @ z))

    @classmethod
    def additive(cls) -> type[Additive]:
        """
        The view whose tensor is the sum, with its merge and its loop.

        >>> assert Function.additive() is Additive
        """
        return Additive


class Additive(AdditiveComarkov, AdditiveTraced, abc.Additive[Function]):
    """
    Python functions with the disjoint union as tensor: the additive view
    of the rig category :class:`Function`, a comarkov category whose merge
    forgets the tag and whose trace is a loop on it.

    Parameters:
        inside : A :class:`Function`, or a callable on the sum ``dom``.
        dom : The domain as a sum, e.g. ``(int, str)`` for int + str.
        cod : The codomain as a sum.

    Example
    -------
    >>> X = Additive.ob(int)
    >>> f = Additive(lambda n, tag: (n + tag, 1 - tag), X @ X, X @ X)
    >>> assert f(1, 0) == (1, 1) and f.inside.dom == Ty(int) | Ty(int)
    >>> assert (Additive.swap(X, X) >> f)(1, 1) == (1, 1)
    """
    category = Function
    inside: Function

    @classmethod
    def strategy(cls, dom=None, cod=None):
        """
        Generate the functions :meth:`Function.strategy` generates, between
        the sums inside ``dom`` and ``cod``.

        >>> f = Additive.strategy(dom=int, cod=Ty(bool) | Ty()).example()
        >>> assert f.dom == Additive.ob(int)
        """
        dom, cod = (x if x is None else cls.ob.cast(x).inside
                    for x in (dom, cod))
        return Function.strategy(dom=dom, cod=cod).map(cls)

    def __init__(self, inside, dom=None, cod=None):
        if dom is not None or cod is not None:
            dom, cod = (type(self).ob.cast(x).inside for x in (dom, cod))
            inside = Function(inside, dom, cod)
        super().__init__(inside)

    def __call__(self, *args):
        return self.inside(*args)

    def apply(self, xs: tuple, tag: int = 0) -> tuple[tuple, int]:
        """ The :meth:`Function.apply` of the function inside. """
        return self.inside.apply(xs, tag)

    def inverse(self) -> Additive:
        """
        The inverse of a reindexing by bijections, e.g. a swap.

        >>> X = Additive.ob(int)
        >>> assert Additive.swap(X, X @ X).inverse()(1, 2) == (1, 0)
        """
        return type(self)(self.inside.inverse())
