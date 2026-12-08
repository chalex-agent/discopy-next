# -*- coding: utf-8 -*-

"""
The category of Python functions with tuple as monoidal product.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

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
from discopy.testable import values
from discopy.utils import (
    AxiomError, assert_istraceable, tuplify, untuplify, category)
from discopy.python import additive, finset, function
from discopy.python.function import Ty, check


def exp(base: Ty, exponent: Ty) -> Ty:
    """
    The exponential of a list of Python types by another.

    Parameters:
        base : The base types.
        exponent : The exponent types.
    """
    base, exponent = map(Ty.cast, (base, exponent))
    return Ty(Callable[
        list(exponent.inside),  # ty: ignore[invalid-type-form]
        tuple[base.inside]])  # ty: ignore[invalid-type-form]


@category
class Function(
        function.Function, ClosedMarkovCategory, CartesianCategory,
        TracedCategory):
    """
    Python function with tuple as tensor.

    Parameters:
        inside : The callable Python object inside the function.
        dom : The domain of the function, i.e. its list of input types.
        cod : The codomain of the function, i.e. its list of output types.

    .. admonition:: Summary

        .. autosummary::

            tensor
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
    def arguments(cls, dom: Ty) -> tuple[tuple, ...]:
        """
        The arguments a function on ``dom`` is called with by an
        extensional equation: a value of each of its types.

        >>> assert len(Function.arguments(Ty(bool, bool))) == 4
        """
        return tuple(product(*map(values, dom.inside)))

    def __call__(self, *xs):
        if self.type_checking:
            check(xs, self.dom)
        ys = self.inside(*xs)
        if self.type_checking:
            check(tuplify(ys, len(self.cod)), self.cod, RuntimeError)
        return ys

    def tensor(self, *others: Function) -> Self:
        """
        The parallel composition of ``n`` functions, called with :code:`@`.

        Parameters:
            others : The other functions to compose in parallel.

        Example
        -------
        >>> add = Function(lambda x, y: x + y, (int, int), (int, ))
        >>> assert add.tensor(add, add)(1, 2, 3, 4, 5, 6) == (3, 7, 11)
        """
        if not others:
            return self
        return self.view(additive.Function.view(self).otimes(
            *map(additive.Function.view, others)))

    @classmethod
    def reindex(cls, psi, dom: Ty, cod: Ty) -> Self:
        """
        The plumbing whose output ``j`` is its input ``psi[j]``, which it
        does not look at: every swap, permutation, copy and discard of a
        tuple is one.

        Parameters:
            psi : The input of each output.
            dom : The domain.
            cod : The codomain.

        >>> f = Function.reindex((1, 0, 1), Ty(int, str), Ty(str, int, str))
        >>> assert f(1, "a") == ("a", 1, "a")
        """
        dom, cod = map(cls.ob.cast, (dom, cod))
        return cls.view(additive.Function.reindex(
            [0], additive.Ty(dom), additive.Ty(cod), [psi]))

    @classmethod
    def view(cls, arrow: additive.Function) -> Self:
        """
        A function on the sums of one row, of the rig
        :class:`additive.Function <discopy.python.additive.Function>`, seen
        as one on its rows, see :meth:`additive.Function.view
        <discopy.python.additive.Function.view>`.

        Raises:
            ValueError : When the domain or the codomain has several rows.

        Example
        -------
        >>> from discopy.python.additive import Function as Additive
        >>> Function.view(Additive.swap(int, str))
        Traceback (most recent call last):
        ...
        ValueError: Expected a function from one row to one, got \
python.additive.Ty(int, str) -> python.additive.Ty(str, int).
        """
        if len(arrow.dom) != 1 or len(arrow.cod) != 1:
            raise ValueError(messages.NOT_ONE_ROW.format(arrow.dom, arrow.cod))
        return cls(arrow.inside, arrow.dom.inside[0], arrow.cod.inside[0])

    @classmethod
    def swap(cls, x: Ty, y: Ty) -> Self:
        """
        The function for swapping two lists of types :code:`x` and :code:`y`.

        Parameters:
            x : The list of types on the left.
            y : The list of types on the right.
        """
        x, y = map(cls.ob.cast, (x, y))
        psi = [*range(len(x), len(x) + len(y)), *range(len(x))]
        return cls.reindex(psi, x @ y, y @ x)

    @classmethod
    def permutation(cls, xs, doms) -> Self:
        """ Permute blocks of arguments. """
        doms = list(map(cls.ob.cast, doms))
        xs = finset.Permutation(xs, len(doms))
        offsets = [0, *accumulate(map(len, doms))]
        psi = [j for i in xs for j in range(offsets[i], offsets[i + 1])]
        dom = cls.ob().tensor(*doms)
        cod = cls.ob().tensor(*(doms[i] for i in xs))
        return cls.reindex(psi, dom, cod)

    braid = swap

    @classmethod
    def copy(cls, x: Ty, n=2) -> Self:
        """
        The function for making :code:`n` copies of a list of types :code:`x`.

        Parameters:
            x : The list of types to copy.
            n : The number of copies.
        """
        x = cls.ob.cast(x)
        return cls.reindex(n * list(range(len(x))), x, x ** n)

    @classmethod
    def discard(cls, dom: Ty) -> Self:
        """
        The function discarding a list of types, i.e. making zero copies.

        Parameters:
            dom : The list of types to discard.
        """
        return cls.copy(dom, 0)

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
        return type(self)(dom=dom, cod=cod, inside=lambda *xs: lambda *ys:
                          self(*(xs + ys) if left else (ys + xs)))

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
        function_type = self.cod.inside[0] if len(self.cod) == 1 else None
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
            ys = tuple(t() for t in traced.inside)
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
