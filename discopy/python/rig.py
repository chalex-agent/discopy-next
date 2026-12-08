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

from discopy import messages
from discopy.abc import (
    AdditiveComarkov, AdditiveTraced, CartesianCategory,
    ClosedMarkovCategory, NearSemiring, RigCategory, TracedCategory)
from discopy.monoidal import List
from discopy.testable import values
from discopy.utils import (
    AxiomError, assert_istraceable, category, factory_name, tuplify,
    untuplify)
from discopy.python import finset, function
from discopy.python.function import check

Row = function.Ty
""" A product of Python types, i.e. a list of them. """


class Ty(List[Row], NearSemiring):
    """
    A sum of products of Python types, i.e. a list of rows: ``@`` is the
    product, which distributes the rows in lexicographic order, and ``|``
    the sum, which concatenates them. ``Ty(int, str)`` is the one row
    int × str and ``Ty(int) | Ty(str)`` the sum int + str.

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
    The exponential of a product of Python types by another.

    Parameters:
        base : The base types.
        exponent : The exponent types.

    >>> exp(Ty(int), Ty(str, str))
    python.rig.Ty(collections.abc.Callable[[str, str], tuple[int]])
    """
    base, exponent = map(Ty.cast, (base, exponent))
    return Ty(Callable[
        list(exponent.row.inside),  # ty: ignore[invalid-type-form]
        tuple[base.row.inside]])  # ty: ignore[invalid-type-form]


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
            for xs in product(*map(values, row.inside)))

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
        """
        base, exponent = map(cls.ob.cast, (base, exponent))
        if left:
            dom, cod = cls.exp(base, exponent) @ exponent, base
            return cls(lambda f, *xs: f(*xs), dom, cod)
        dom, cod = exponent @ cls.exp(base, exponent), base
        return cls(lambda *xs: xs[-1](*xs[:-1]), dom, cod)

    def curry(self, n=1, left=True) -> Self:
        """
        Currying, i.e. turn a binary function into a function-valued function.
        Currying no type is the identity.

        Parameters:
            n : The number of types to curry.
            left : Whether to curry on the left or right.

        Raises:
            ValueError : When ``n`` is negative or more than the domain has.
        """
        if n < 0 or n > len(self.dom):
            raise ValueError(messages.NOT_SPLITTABLE.format(n, self.dom))
        if not n:
            return self
        if left:
            dom = self.dom[:len(self.dom) - n]
            cod = self.exp(self.cod, self.dom[len(self.dom) - n:])
        else:
            dom, cod = self.dom[n:], self.exp(self.cod, self.dom[:n])
        return type(self)(lambda *xs: lambda *ys: self(
            *(xs + ys) if left else (ys + xs)), dom, cod)

    def base_and_exponent(self, n: int, left: bool) -> tuple[Ty, Ty]:
        """
        The base and exponent that :meth:`uncurry` evaluates, read off the
        ``Callable`` type of the codomain, on either side.

        Parameters:
            n : The number of types to uncurry.
            left : Whether to uncurry on the left or right.

        Raises:
            ValueError : When the codomain is not one ``Callable`` type
                returning a ``tuple``, or its exponent has more than ``n``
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
        function_type = self.cod.inside[0].inside[0] if len(
            self.cod.inside) == 1 and len(self.cod) == 1 else None
        if get_origin(function_type) is not Callable:
            raise ValueError(messages.NOT_EXPONENTIAL.format(self, self.cod))
        *exponent, base = function_type.__args__
        if get_origin(base) is not tuple:
            raise ValueError(messages.NOT_EXPONENTIAL.format(self, self.cod))
        base, exponent = Ty(*base.__args__), Ty(*exponent)
        if n < len(exponent):
            raise ValueError(messages.NOT_UNCURRIABLE.format(
                n, len(exponent), self.cod))
        return base, exponent

    def fix(self, n=1) -> Self:
        """
        The parameterised fixed point of a function ``f : A @ X -> X`` over
        the last ``n`` types ``X`` of its domain, i.e. ``fix(f) : A -> X``
        sends ``a`` to the fixed point of ``x -> f(a, x)`` reached by
        iteration from the default instance ``t()`` of each traced type
        ``t``, e.g. ``0`` for ``int``, which stops when two iterates are
        equal.

        Parameters:
            n : The number of types to take the fixed point over.

        Example
        -------
        The golden ratio is the fixed point of ``x -> 1 + x / (1 + x)``:

        >>> phi = Function(lambda x: 1 + x / (1 + x), float, float).fix()
        >>> assert phi() == (1 + 5 ** .5) / 2

        Note
        ----
        A feedback with no fixed point reachable from the seed does not
        terminate, as the function it would compute has no value.
        """
        if n < 0 or n > len(self.dom):
            raise ValueError
        if n == 0:
            return self
        traced = self.dom[len(self.dom) - n:]
        if self.cod != traced:
            raise AxiomError(messages.NOT_TRACEABLE.format(traced, self.cod))

        def inside(*xs):
            ys = tuple(t() for t in traced.row.inside)
            while (zs := tuplify(self(*xs, *ys), n)) != ys:
                ys = zs
            return untuplify(ys)
        return type(self)(inside, self.dom[:len(self.dom) - n], self.cod)

    def trace(self, n=1, left=False):
        """
        The multiplicative trace of a function ``f : A @ X -> B @ X`` over
        the last ``n`` types ``X``, i.e. the function sending ``a`` to the
        ``B`` part of ``f(a, x)`` at the fixed point ``x`` of ``x -> f(a, x)``
        given by :meth:`fix`: the trace of a cartesian category with a
        fixed-point operator, see `nLab
        <https://ncatlab.org/nlab/show/traced+monoidal+category>`_.

        Parameters:
            n : The number of types to trace over.
            left : Whether to trace the first ``n`` types instead, see
                :meth:`~discopy.abc.SymmetricCategory.left_trace`.

        Example
        -------
        >>> f = Function(lambda x, y: (x + y, 1), (int, int), (int, int))
        >>> assert f.trace()(5) == 6
        >>> g = Function(lambda y, x: (1, x + y), (int, int), (int, int))
        >>> assert g.trace(left=True)(5) == 6
        """
        if n == 0:
            return self
        if left:
            return self.left_trace(n)
        assert_istraceable(self, n)
        dom, cod, traced = self.dom[:-n], self.cod[:-n], self.dom[-n:]
        fixed = (self >> self.discard(cod) @ traced).fix(n)
        return self.copy(dom) >> dom @ fixed\
            >> self >> cod @ self.discard(traced)

    exp = over = under = staticmethod(lambda x, y: exp(x, y))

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
        ``n`` rows goes back in on the same row of the domain.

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

        def inside(*args):
            xs, tag = self.apply(*dom.split(args))
            while tag >= k:
                xs, tag = self.apply(xs, tag - k + m)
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


class Additive(AdditiveComarkov, AdditiveTraced):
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
