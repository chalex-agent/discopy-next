# -*- coding: utf-8 -*-

"""
The category of Python functions with tuple as monoidal product.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Function
    Divergence

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        exp
        exponential
        fixed_point
"""

from __future__ import annotations

from collections.abc import Callable
from itertools import accumulate, product
from typing import Self, get_origin

from discopy import messages
from discopy.abc import (
    CartesianCategory, ClosedMarkovCategory, ClosedMonoidalCategory,
    ClosedSymmetricCategory, ResiduatedMonoid, TracedCategory)
from discopy.testable import values
from discopy.utils import (
    AxiomError, assert_isinstance, assert_istraceable, tuplify, untuplify,
    category)
from discopy.python import finset, function


class Ty(function.Ty, ResiduatedMonoid):
    """
    Lists of Python types, with the type of functions from one to another as
    exponential, on either side: the residuated monoid the objects of a
    closed category are, see :func:`exp`.

    >>> assert Ty(int) << Ty(str) == Ty(str) >> Ty(int) == exp(int, str)
    """
    def over(self, other: Ty) -> Ty:
        return exp(self, other)

    def under(self, other: Ty) -> Ty:
        return exp(self, other)


def exp(base: Ty, exponent: Ty) -> Ty:
    """
    The exponential of a list of Python types by another, i.e. the type of
    the functions from ``exponent`` to ``base``: the base itself when the
    exponent is the unit ``Ty()``.

    Parameters:
        base : The base types.
        exponent : The exponent types.
    """
    base, exponent = map(Ty.cast, (base, exponent))
    if exponent == Ty():
        return base
    return Ty(Callable[
        list(exponent.inside),  # ty: ignore[invalid-type-form]
        tuple[base.inside]])  # ty: ignore[invalid-type-form]


def exponential(typ) -> tuple[Ty, Ty] | None:
    """
    The base and the exponent of a type built by :func:`exp`, or ``None``
    for any other type.

    Parameters:
        typ : The type, e.g. ``Callable[[int], tuple[str]]``.

    >>> assert exponential(exp(Ty(int), Ty(str)).inside[0]) == (
    ...     Ty(int), Ty(str))
    >>> assert exponential(int) is None
    """
    if get_origin(typ) is not Callable:
        return None
    *exponent, base = typ.__args__
    if get_origin(base) is not tuple:
        return None
    return Ty(*base.__args__), Ty(*exponent)


class Divergence(ValueError):
    """
    A fixed point the iterates never reach, as they cycle.

    >>> Function(lambda x: not x, bool, bool).fix()()
    Traceback (most recent call last):
    ...
    discopy.python.multiplicative.Divergence: No fixed point from (False,): \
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
    dom: Ty
    cod: Ty
    ob = Ty

    currying_eta_left = ClosedMonoidalCategory.currying_eta_left\
        .extensionally()
    currying_eta_right = ClosedMonoidalCategory.currying_eta_right\
        .extensionally()
    currying_naturality_left = ClosedMonoidalCategory\
        .currying_naturality_left.extensionally()
    currying_naturality_right = ClosedMonoidalCategory\
        .currying_naturality_right.extensionally()
    currying_symmetry = ClosedSymmetricCategory.currying_symmetry\
        .extensionally()

    joining = TracedCategory.joining.failing(
        messages.SEEDED_TRACE)
    strength = TracedCategory.strength.failing(
        messages.SEEDED_TRACE)
    tightening = TracedCategory.tightening.failing(
        messages.SEEDED_TRACE)
    sliding = TracedCategory.sliding.failing(
        messages.SEEDED_TRACE)
    delay_feedback = TracedCategory.delay_feedback.failing(
        messages.SEEDED_TRACE)
    trace_iteration_left = TracedCategory.trace_iteration_left.failing(
        messages.SEEDED_TRACE)
    trace_iteration_right = TracedCategory.trace_iteration_right.failing(
        messages.SEEDED_TRACE)
    trace_superposing_left = TracedCategory.trace_superposing_left.failing(
        messages.SEEDED_TRACE)
    trace_superposing_right = TracedCategory.trace_superposing_right.failing(
        messages.SEEDED_TRACE)
    trace_naturality_left = TracedCategory.trace_naturality_left.failing(
        messages.SEEDED_TRACE)
    trace_naturality_right = TracedCategory.trace_naturality_right.failing(
        messages.SEEDED_TRACE)
    trace_dinaturality_left = TracedCategory.trace_dinaturality_left.failing(
        messages.SEEDED_TRACE)
    trace_dinaturality_right = TracedCategory.trace_dinaturality_right.failing(
        messages.SEEDED_TRACE)

    @classmethod
    def arguments(cls, dom: Ty) -> tuple[tuple, ...]:
        """
        The arguments a function on ``dom`` is called with by an
        extensional equation: a value of each of its types.

        >>> assert len(Function.arguments(Ty(bool, bool))) == 4
        """
        return tuple(product(*map(values, dom.inside)))

    @classmethod
    def graph(cls, term: Function,
              sample: Callable[[Ty, Ty], list[Function]]) -> tuple:
        """
        The outputs of a function on the arguments of its domain, in their
        order, which :meth:`~discopy.testable.Axiom.extensionally` compares:
        the arguments of a function type are the functions ``sample`` gives
        from its exponent to its base, and an output of a function type is
        replaced by its own graph.

        Parameters:
            term : The function to tabulate.
            sample : The functions to call ``term`` on, for each function
                type of its domain, by its exponent and its base.

        >>> f = Function(lambda x: lambda y: x and y, bool, exp(bool, bool))
        >>> assert Function.graph(f, sample=None) == (
        ...     (((False, ), (False, )), ), (((False, ), (True, )), ))
        >>> ev = Function.ev(Ty(bool), Ty(bool))
        >>> sample = lambda dom, cod: [Function(lambda x: not x, dom, cod)]
        >>> assert Function.graph(ev, sample) == ((True, ), (False, ))
        """
        def points(typ):
            parts = exponential(typ)
            return values(typ) if parts is None\
                else tuple(sample(*parts[::-1]))

        def normal(x, typ):
            parts = exponential(typ)
            return x if parts is None\
                else cls.graph(cls(x, *parts[::-1]), sample)
        return tuple(
            tuple(map(normal, tuplify(term(*args), len(term.cod)),
                      term.cod.inside))
            for args in product(*map(points, term.dom.inside)))

    @classmethod
    def strategy(cls, *, dom=None, cod=None):
        """
        Generate tabled functions: each argument of ``dom``, a value of each
        of its types, goes to an argument of ``cod`` drawn at random,
        rejecting a domain with arguments and a codomain with none.

        >>> from hypothesis import find
        >>> f = find(Function.strategy(dom=bool, cod=bool), lambda f: f(True))
        >>> assert f(True) is True and f(False) in (False, True)
        """
        from hypothesis import reject, strategies as st

        @st.composite
        def functions(draw):
            x, y = (draw(cls.ob.strategy()) if z is None else cls.ob.cast(z)
                    for z in (dom, cod))
            xs, ys = cls.arguments(x), cls.arguments(y)
            if xs and not ys:
                return reject()
            table = {args: draw(st.sampled_from(ys)) for args in xs}
            return cls(lambda *args: untuplify(table[args]), x, y)
        return functions()

    def __call__(self, *xs):
        if self.type_checking:
            if len(xs) != len(self.dom):
                raise ValueError
            for (x, t) in zip(xs, self.dom.inside):
                callable(x) or assert_isinstance(x, t)
        ys = self.inside(*xs)
        if self.type_checking:
            if len(self.cod) != 1 and (
                    not isinstance(ys, tuple) or len(self.cod) != len(ys)):
                raise RuntimeError
            for (y, t) in zip(tuplify(ys, len(self.cod)), self.cod.inside):
                callable(y) or assert_isinstance(y, t)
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
        factors = (self, ) + others
        offsets = [0, *accumulate(len(factor.dom) for factor in factors)]

        def inside(*xs):
            return untuplify(sum((
                tuplify(
                    factor(*xs[offsets[i]:offsets[i + 1]]), len(factor.cod))
                for i, factor in enumerate(factors)), ()))
        dom = self.dom.tensor(*(other.dom for other in others))
        cod = self.cod.tensor(*(other.cod for other in others))
        return type(self)(inside, dom, cod)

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
        psi = tuple(psi)
        return cls(lambda *xs: untuplify(tuple(xs[i] for i in psi)),
                   *map(cls.ob.cast, (dom, cod)))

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
        if exponent == Ty():
            return cls.id(base)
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
        ``t``, e.g. ``0`` for ``int``, see :func:`fixed_point`.

        Parameters:
            n : The number of types to take the fixed point over.

        Example
        -------
        The golden ratio is the fixed point of ``x -> 1 + x / (1 + x)``:

        >>> phi = Function(lambda x: 1 + x / (1 + x), float, float).fix()
        >>> assert phi() == (1 + 5 ** .5) / 2

        Note
        ----
        A feedback whose iterates cycle raises :class:`Divergence`, and one
        whose iterates neither repeat nor stop does not terminate, as the
        function it would compute has no value.
        """
        if n < 0 or n > len(self.dom):
            raise ValueError
        if n == 0:
            return self
        traced = self.dom[len(self.dom) - n:]
        if self.cod != traced:
            raise AxiomError(messages.NOT_TRACEABLE.format(traced, self.cod))

        def inside(*xs):
            seed = tuple(t() for t in traced.inside)
            return untuplify(fixed_point(
                lambda ys: tuplify(self(*xs, *ys), n), seed))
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
