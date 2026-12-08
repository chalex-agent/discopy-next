# -*- coding: utf-8 -*-

"""
The rig category of Python functions on sums of products, with the disjoint
union as tensor ``@`` and the product of tuples as
:meth:`~Function.otimes`.

An object is a :class:`Ty`, a sum of rows, each row a product of Python
types, i.e. a :class:`python.Ty <discopy.python.function.Ty>`. A function
on ``dom`` is called on the values of one row of ``dom`` followed by its
tag, the index of the row, which is left out when ``dom`` has a single row.
It returns the values of a row of ``cod``, a single value bare as in
:mod:`~discopy.python.multiplicative`, in a pair with its tag when ``cod``
has several rows.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Function
    Reindexing
"""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass
from itertools import accumulate, product
from typing import Self

from discopy import messages
from discopy.abc import (
    ComarkovCategory, NearSemiring, RigCategory, TracedCategory)
from discopy.monoidal import List
from discopy.testable import values
from discopy.utils import factory_name, tuplify, untuplify
from discopy.python import finset, function
from discopy.python.function import check

Row = function.Ty
""" A product of Python types, i.e. a list of them. """


class Ty(List[Row], NearSemiring):
    """
    A sum of products of Python types, i.e. a list of rows, with the
    concatenation ``@`` as sum and the rows distributed, in lexicographic
    order, as the product :meth:`otimes`. A Python type stands for the row
    of that type alone.

    Parameters:
        inside : The rows of the sum, or types standing for one-type rows.

    Example
    -------
    >>> assert Ty(int, str) == Ty(Row(int), Row(str))
    >>> Ty(int, str).otimes(Ty(bool, float))
    python.additive.Ty(monoidal.List[type](int, bool), \
monoidal.List[type](int, float), monoidal.List[type](str, bool), \
monoidal.List[type](str, float))
    """
    def __init__(self, *inside: Row | type):
        super().__init__(
            *(x if isinstance(x, Row) else Row(x) for x in inside))

    def otimes(self, *others: Ty) -> Ty:
        result = self
        for other in others:
            result = type(self)(
                *(x @ y for x in result.inside for y in other.inside))
        return result

    @classmethod
    def one(cls) -> Ty:
        """
        The unit of the product, the sum of one empty row.

        >>> assert Ty.one() == Ty(Row())
        """
        return cls(Row())

    @classmethod
    def generator_strategy(cls):
        """
        Generate the sums of one row of at most two types, ``bool`` or
        ``None``, whose values :func:`testable.values` lists in full.

        >>> x = Ty.generator_strategy().example()
        >>> assert len(x) == 1 and len(x.inside[0]) <= 2
        """
        from hypothesis import strategies as st
        types = st.sampled_from((bool, type(None)))
        return st.lists(types, max_size=2).map(lambda ts: cls(Row(*ts)))

    @classmethod
    def generator_repr(cls, generator: Row) -> str:
        """ A row of one type prints as that type, see :meth:`__init__`. """
        return List.generator_repr(generator.inside[0])\
            if len(generator) == 1 else repr(generator)

    def split(self, args: tuple) -> tuple[tuple, int]:
        """
        The values and the tag of the arguments of a function on ``self``.

        >>> assert Ty(int).split((1, )) == ((1, ), 0)
        >>> assert Ty(int, str).split(("a", 1)) == (("a", ), 1)
        """
        return (args, 0) if len(self) == 1 else (args[:-1], args[-1])

    def join(self, xs: tuple, tag: int) -> tuple:
        """ The arguments of a function on ``self``, inverse to :meth:`split`.

        >>> assert Ty(int, str).join(("a", ), 1) == ("a", 1)
        """
        return xs if len(self) == 1 else (*xs, tag)

    def wrap(self, xs: tuple, tag: int):
        """
        The result of a function into ``self``.

        >>> assert Ty(int).wrap((1, ), 0) == 1
        >>> X = Ty(int, Row(str, str))
        >>> assert X.wrap(("a", "b"), 1) == (("a", "b"), 1)
        """
        return untuplify(xs) if len(self) == 1 else (untuplify(xs), tag)

    def unwrap(self, result) -> tuple[tuple, int]:
        """
        The values and the tag of the result of a function into ``self``,
        inverse to :meth:`wrap`.

        >>> assert Ty(int, Row(str, str)).unwrap((("a", "b"), 1)) == (
        ...     ("a", "b"), 1)
        """
        obj, tag = (result, 0) if len(self) == 1 else result
        return tuplify(obj, len(self.inside[tag])), tag

    @classmethod
    def cast(cls, atoms) -> Ty:
        """
        A sum of rows, from a tuple of rows or types or a single type.

        Raises:
            TypeError : On a single row, which is a product: its sum of one
                row is ``Ty(row)``, see :meth:`Function.view`.
        """
        if isinstance(atoms, Row):
            raise TypeError(messages.MIXED_LEVELS.format(
                factory_name(cls), factory_name(Row)))
        return super().cast(atoms)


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
    >>> f = Reindexing((1, 0), ((1, 0), ()), Ty(Row(int, str), Row()),
    ...                Ty(Row(), Row(str, int)))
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
        bijective = sorted(self.phi) == list(range(len(self.cod))) and all(
            sorted(psi) == list(range(len(self.dom.inside[tag])))
            for tag, psi in enumerate(self.psi))
        if not bijective:
            raise ValueError(messages.ONLY_BIJECTION_INVERSE)
        phi = len(self.cod) * [0]
        psi: list[tuple[int, ...]] = len(self.cod) * [()]
        for tag, (target, row) in enumerate(zip(self.phi, self.psi)):
            phi[target] = tag
            psi[target] = tuple(row.index(i) for i in range(len(row)))
        return Reindexing(tuple(phi), tuple(psi), self.cod, self.dom)


class Function(
        function.Function, ComarkovCategory, TracedCategory, RigCategory):
    """
    Python functions on sums of products: a rig category, whose sum, the
    tensor, is the disjoint union, a comarkov category whose merge is the
    codiagonal and whose noise is the empty function, with the additive
    trace. Its multiplicative view, with the product of tuples as tensor,
    is :class:`multiplicative.Function
    <discopy.python.multiplicative.Function>`, on the sums of one row.

    Parameters:
        inside : The callable Python object inside the function.
        dom : The domain of the function, i.e. its sum of input rows.
        cod : The codomain of the function, i.e. its sum of output rows.

    Example
    -------
    >>> f = Function(lambda x, tag: (x, 1 - tag), Ty(int, int), Ty(int, int))
    >>> g = Function(lambda x, y: x + y, Ty(Row(int, int)), Ty(int))
    >>> h = f.otimes(g)
    >>> assert h.dom == Ty(Row(int, int, int), Row(int, int, int))
    >>> assert h(1, 2, 3, 0) == ((1, 5), 1)

    .. admonition:: Summary

        .. autosummary::

            tensor
            otimes
            reindex
            swap
            distributor
            trace
            merge
            noise
            twist
            view
    """
    ob = Ty

    @classmethod
    def arguments(cls, dom: Ty) -> tuple[tuple, ...]:
        """
        The arguments a function on ``dom`` is called with by an
        extensional equation: the values of a row, with its tag.

        >>> assert Function.arguments(Ty(bool, type(None))) == (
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

        >>> f = Function(lambda x: ((x, x), 1), int, Ty(int, Row(int, int)))
        >>> assert f.as_arguments(f(1)) == (1, 1, 1)
        """
        return self.cod.join(*self.cod.unwrap(result))

    def apply(self, xs: tuple, tag: int = 0) -> tuple[tuple, int]:
        """
        The values and the tag of the output on the values ``xs`` of the
        row ``tag``.

        >>> X = Ty(int, int)
        >>> f = Function(lambda x, tag: (x, 1 - tag), X, X)
        >>> assert f.apply((42, ), 0) == ((42, ), 1)
        """
        return self.cod.unwrap(self(*self.dom.join(xs, tag)))

    def tensor(self, *others: Function) -> Self:
        """
        The disjoint union of ``n`` functions, called with :code:`@`.

        Parameters:
            others : The other functions to take the disjoint union with.

        Example
        -------
        >>> f = Function(lambda x: -x, (int, ), (int, ))
        >>> assert f.tensor(f, f)(1, 2) == (-1, 2)
        """
        if not others:
            return self
        factors = (self, ) + others
        doms = [0, *accumulate(len(factor.dom) for factor in factors)]
        cods = [0, *accumulate(len(factor.cod) for factor in factors)]
        dom = self.dom.tensor(*(other.dom for other in others))
        cod = self.cod.tensor(*(other.cod for other in others))

        def inside(*args):
            xs, tag = dom.split(args)
            i = bisect_right(doms, tag) - 1
            ys, tag = factors[i].apply(xs, tag - doms[i])
            return cod.wrap(ys, tag + cods[i])
        return type(self)(inside, dom, cod)

    def otimes(self, *others: Function) -> Self:
        """
        The product of ``n`` functions: on the row ``(i, j)`` of
        ``self.dom.otimes(other.dom)``, ``self`` takes the values of row
        ``i`` and ``other`` the rest, and their outputs go to the row
        ``(k, l)`` of the codomain, see :meth:`Ty.otimes`.

        Parameters:
            others : The other functions to take the product with.

        Example
        -------
        >>> X = Ty(int, int)
        >>> f = Function(lambda x, tag: (x, 1 - tag), X, X)
        >>> g = Function(lambda s: s + "!", str, str)
        >>> assert f.otimes(g)(1, "a", 1) == ((1, "a!"), 0)
        """
        if not others:
            return self
        f, g = self, others[0].otimes(*others[1:])
        dom, cod = f.dom.otimes(g.dom), f.cod.otimes(g.cod)

        def inside(*args):
            xs, tag = dom.split(args)
            i, j = divmod(tag, len(g.dom))
            n = len(f.dom.inside[i])
            (ys, k), (zs, l) = f.apply(xs[:n], i), g.apply(xs[n:], j)
            return cod.wrap(ys + zs, k * len(g.cod) + l)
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

        >>> X = Ty(int, str)
        >>> f = Function.reindex((1, 0), X, Ty(str, int))
        >>> assert f(1, 0) == (1, 1) and f("a", 1) == ("a", 0)
        """
        dom, cod = map(cls.ob.cast, (dom, cod))
        psi = tuple(map(tuple, psi)) if psi is not None else tuple(
            tuple(range(len(row))) for row in dom.inside)
        return cls(Reindexing(tuple(phi), psi, dom, cod), dom, cod)

    @classmethod
    def swap(cls, x: Ty, y: Ty) -> Self:
        """
        Swap the tags of a disjoint union from `x @ y` to `y @ x`.

        Parameters:
            x : The sum on the left.
            y : The sum on the right.
        """
        x, y = map(cls.ob.cast, (x, y))
        phi = [len(y) + tag for tag in range(len(x))] + list(range(len(y)))
        return cls.reindex(phi, x @ y, y @ x)

    @classmethod
    def permutation(cls, xs, doms) -> Self:
        """ Permute the tags of a disjoint union. """
        doms = list(map(cls.ob.cast, doms))
        xs = finset.Permutation(xs, len(doms))
        inverse = xs.dagger()
        starts = list(accumulate((len(doms[i]) for i in xs), initial=0))
        offsets = [starts[inverse[block]] for block in range(len(doms))]
        phi = [offsets[block] + tag for block, dom in enumerate(doms)
               for tag in range(len(dom))]
        dom = cls.ob().tensor(*doms)
        cod = cls.ob().tensor(*(doms[i] for i in xs))
        return cls.reindex(phi, dom, cod)

    @classmethod
    def distributor(cls, x: Ty, y: Ty, z: Ty) -> Self:
        """
        The left distributor from ``x.otimes(y @ z)`` to
        ``x.otimes(y) @ x.otimes(z)``, which moves rows and no value.

        >>> f = Function.distributor(Ty(int, str), Ty(bool), Ty(float))
        >>> assert f(1, 2.5, 1) == ((1, 2.5), 2)
        """
        x, y, z = map(cls.ob.cast, (x, y, z))
        phi = finset.Function.distributor(len(x), len(y), len(z))
        return cls.reindex(phi, x.otimes(y @ z), x.otimes(y) @ x.otimes(z))

    def inverse(self) -> Self:
        """
        The inverse of a reindexing by bijections, e.g. a swap: a function
        is no dagger category, and only those remember their inverse.

        >>> X = Function.ob(int)
        >>> assert Function.swap(X, X @ X).inverse()(1, 2) == (1, 0)
        """
        if not isinstance(self.inside, Reindexing):
            raise ValueError(messages.ONLY_BIJECTION_INVERSE)
        return type(self)(self.inside.inverse(), self.cod, self.dom)

    def trace(self, n=1, left=False) -> Self:
        """
        The additive trace of a function, i.e. a loop: an output on one of
        the last ``n`` rows goes back in on the same row of the domain.

        Parameters:
            n : The number of rows to trace over.
            left : Whether to trace the first ``n`` rows instead, see
                :meth:`~discopy.abc.SymmetricCategory.left_trace`.
        """
        if n == 0:
            return self
        if left:
            return self.left_trace(n)
        dom, cod = self.dom[:-n], self.cod[:-n]

        def inside(*args):
            xs, tag = self.apply(*dom.split(args))
            while tag >= len(cod):
                xs, tag = self.apply(xs, tag - len(cod) + len(dom))
            return cod.wrap(xs, tag)
        return type(self)(inside, dom, cod)

    @classmethod
    def merge(cls, x: Ty, n=2) -> Self:
        """
        Merge :code:`n` copies of a sum :code:`x` into one.

        Parameters:
            x : The sum to merge.
            n : The number of copies.
        """
        x = cls.ob.cast(x)
        return cls.reindex(
            [tag % len(x) for tag in range(n * len(x))], x ** n, x)

    @classmethod
    def twist(cls, dom: Ty) -> Self:
        """ The twist of a disjoint union is its identity. """
        return cls.id(dom)

    @classmethod
    def view(cls, arrow) -> Self:
        """
        A function seen in ``cls``: a function on rows, of the
        multiplicative view, as one on the sums of those rows alone.

        >>> from discopy.python import multiplicative
        >>> add = multiplicative.Function(
        ...     lambda x, y: x + y, (int, int), (int, ))
        >>> assert Function.view(add).dom == Ty(Row(int, int))
        >>> assert multiplicative.Function.view(Function.view(add)) == add
        """
        if isinstance(arrow.dom, Row):
            return cls(arrow.inside, Ty(arrow.dom), Ty(arrow.cod))
        return super().view(arrow)

    @classmethod
    def multiplicative(cls):
        """
        The view whose tensor is the product, on the sums of one row:
        :class:`multiplicative.Function
        <discopy.python.multiplicative.Function>`, whose objects are rows.

        >>> from discopy.python import multiplicative
        >>> assert Function.multiplicative() is multiplicative.Function
        """
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.python import multiplicative
        return multiplicative.Function


Swap = Function.swap
Id = Function.id
Merge, Noise = Function.merge, Function.noise
