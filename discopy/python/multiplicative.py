# -*- coding: utf-8 -*-

"""
The category of Python functions with tuple as monoidal product, the
multiplicative view of the rig category :mod:`~discopy.python.additive`.

It is derived from the rig, see
:meth:`~discopy.abc.RigCategory.multiplicative`: its objects are the sums of
rows with the product as tensor, its arrows the functions of the rig with
:meth:`~discopy.python.additive.Function.otimes` as tensor. This module only
gives them what the product has beyond a monoidal category: the positions of
a product of types, and its swap, copy, exponentials and fixed points.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Function

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        exp
"""

from __future__ import annotations

from collections.abc import Callable
from itertools import accumulate, product
from typing import Self, get_origin

from discopy import messages
from discopy.abc import (
    CartesianCategory, ClosedMarkovCategory, TracedCategory)
from discopy.utils import (
    AxiomError, assert_istraceable, category, factory_name, tuplify,
    untuplify)
from discopy.python import additive, finset
from discopy.python.additive import Row


@additive.Ty.multiplicative
class Ty:
    """
    A product of Python types, i.e. a sum of one row seen with the product
    as its tensor ``@``: its generators are Python types and its positions
    are those of its row.

    Parameters:
        inside : The types of the product.

    Example
    -------
    >>> X = Ty(int, str)
    >>> assert X == Ty(int) @ Ty(str) and X.inside == (Row(int, str), )
    >>> assert len(X) == 2 and X[1:] == Ty(str) and Ty() == Ty.one()
    >>> X
    python.multiplicative.Ty(int, str)
    """
    @property
    def row(self) -> Row:
        """
        The row of a product, its only summand.

        >>> Ty.view(additive.Ty(int, str)).row
        Traceback (most recent call last):
        ...
        ValueError: Expected one row, got python.additive.Ty(int, str).
        """
        if len(self.inside) != 1:
            raise ValueError(messages.NOT_ONE_ROW_TY.format(
                additive.Ty.view(self)))
        return self.inside[0]

    def __len__(self) -> int:
        return len(self.row)

    def __getitem__(self, key: int | slice) -> Ty:
        types = self.row.inside[key]
        return type(self)(*types) if isinstance(key, slice)\
            else type(self)(types)

    @classmethod
    def cast(cls, atoms) -> Ty:
        """
        A product, from a tuple of types, a single type or a row.

        >>> assert Ty.cast(Row(int, str)) == Ty.cast((int, str))
        """
        if isinstance(atoms, Row):
            return cls(*atoms.inside)
        return additive.Ty.cast.__func__(cls, atoms)

    def __repr__(self):
        if len(self.inside) != 1:
            return f"{factory_name(type(self))}.view(" \
                f"{additive.Ty.view(self)!r})"
        return f"{factory_name(type(self))}(" \
            f"{', '.join(map(Row.generator_repr, self.row.inside))})"

    __str__ = __repr__


def exp(base: Ty, exponent: Ty) -> Ty:
    """
    The exponential of a product of Python types by another.

    Parameters:
        base : The base types.
        exponent : The exponent types.

    >>> exp(Ty(int), Ty(str, str))
    python.multiplicative.Ty(collections.abc.Callable[[str, str], tuple[int]])
    """
    base, exponent = map(Ty.cast, (base, exponent))
    return Ty(Callable[
        list(exponent.row.inside),  # ty: ignore[invalid-type-form]
        tuple[base.row.inside]])  # ty: ignore[invalid-type-form]


@category
@additive.Function.multiplicative
class Function(ClosedMarkovCategory, CartesianCategory, TracedCategory):
    """
    Python function with tuple as tensor.

    Parameters:
        inside : The callable Python object inside the function.
        dom : The domain of the function, i.e. its product of input types.
        cod : The codomain of the function, i.e. its product of output
            types.

    Example
    -------
    >>> add = Function(lambda x, y: x + y, (int, int), (int, ))
    >>> assert add.tensor(add, add)(1, 2, 3, 4, 5, 6) == (3, 7, 11)
    >>> assert Function.swap(int, str)(1, "a") == ("a", 1)

    .. admonition:: Summary

        .. autosummary::

            tensor
            permutation
            swap
            copy
            discard
            ev
            curry
            uncurry
            fix
            trace
    """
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
        The function for swapping two products :code:`x` and :code:`y`.

        Parameters:
            x : The product on the left.
            y : The product on the right.
        """
        return cls.permutation([1, 0], [x, y])

    @classmethod
    def copy(cls, x: Ty, n=2) -> Self:
        """
        The function for making :code:`n` copies of :code:`x`, the row of
        each copy that of ``x``.

        Parameters:
            x : The product to copy.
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
        return type(self)(lambda *xs: lambda *ys: self.__call__(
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
        function_type = self.cod.row.inside[0] if len(self.cod) == 1\
            else None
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
            while (zs := tuplify(self.__call__(*xs, *ys), n)) != ys:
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
