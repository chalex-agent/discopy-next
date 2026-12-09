# -*- coding: utf-8 -*-

"""
The category of Python functions with disjoint union as monoidal product.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Function
"""

from __future__ import annotations

from bisect import bisect_right
from functools import cache
from itertools import accumulate
from typing import Self

from discopy import messages
from discopy.abc import CocartesianCategory, TracedCategory
from discopy.testable import Extensional, values
from discopy.utils import assert_isinstance
from discopy.python import finset, function
from discopy.python.function import Divergence, Ty, fixed_point


class Function(
        function.Function, CocartesianCategory, TracedCategory):
    """
    Python functions with disjoint union as tensor: a cocartesian category,
    whose merge is the codiagonal and whose noise is the empty function.

    Parameters:
        inside : The callable Python object inside the function.
        dom : The domain of the function, i.e. its list of input types.
        cod : The codomain of the function, i.e. its list of output types.

    .. admonition:: Summary

        .. autosummary::

            tensor
            swap
            trace
            merge
            noise
            twist
    """

    def __init__(self, inside, dom, cod, is_swap_of=None):
        self.is_swap_of = is_swap_of
        super().__init__(inside, dom, cod)

    @classmethod
    def arguments(cls, dom: Ty) -> tuple[tuple, ...]:
        """
        The arguments a function on ``dom`` is called with by an
        extensional equation: a value of one of its types, with its tag.

        >>> assert Function.arguments(Ty(bool, type(None))) == (
        ...     (False, 0), (True, 0), (None, 1))
        """
        return tuple(
            (value, tag) for tag, typ in enumerate(dom.inside)
            for value in values(typ))

    def apply(self, obj, tag=0) -> tuple:
        """
        The output on a value of the summand ``tag`` of the domain, as a
        value and the tag of its summand of the codomain.

        >>> f = Function(lambda x: (x, 1), int, (str, int))
        >>> assert f.apply(42) == (42, 1)
        >>> assert Function(lambda x: -x, int, int).apply(42) == (-42, 0)
        """
        result = self(obj, tag)
        return (result, 0) if len(self.cod) == 1 else result

    @classmethod
    def graph(cls, term: Function) -> tuple:
        """
        The outputs of a function on the :meth:`arguments` of its domain, in
        their order, each a value and its tag, or ``None`` when the function
        diverges, see :class:`~discopy.python.function.Divergence`.

        >>> f = Function(lambda x: (x, 0) if x else (x, 1), bool, (bool, bool))
        >>> assert Function.graph(f) == ((False, 1), (True, 0))
        """
        def point(args):
            try:
                return term.apply(*args)
            except Divergence:
                return None
        return tuple(map(point, cls.arguments(term.dom)))

    @classmethod
    def Equation(cls, *terms: Function) -> Extensional:
        """
        The equation of functions, compared by their :meth:`graph`, where a
        loop that does not terminate is the value ⊥.

        >>> X = Ty(int)
        >>> loop = Function(lambda x, tag: (x, 1), X @ X, X @ X).trace()
        >>> assert Function.Equation(loop, loop >> Function.id(X))
        """
        return Extensional(*terms).modulo(cls.graph)

    @classmethod
    def strategy(cls, *, dom=None, cod=None):
        """
        Generate tabled functions: each argument of ``dom``, a value of one
        of its summands with its tag, goes to an argument of ``cod`` drawn at
        random, rejecting a domain with arguments and a codomain with none.

        >>> from hypothesis import find
        >>> f = find(Function.strategy(dom=bool, cod=(int, str)),
        ...          lambda f: f.apply(True)[1] == 1)
        >>> assert f.apply(True)[1] == 1 and f.apply(False)[1] in (0, 1)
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

            def inside(obj, tag=0):
                obj, tag = table[obj, tag]
                return obj if len(y) == 1 else (obj, tag)
            return cls(inside, x, y)
        return functions()

    def __call__(self, obj, tag=0):
        if self.type_checking:
            assert_isinstance(obj, self.dom.inside[tag])
        result = self.inside(obj, *(() if len(self.dom) == 1 else (tag, )))
        if self.type_checking:
            obj, tag = (result, 0) if len(self.cod) == 1 else result
            assert_isinstance(obj, self.cod.inside[tag])
        return result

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

        def inside(obj, tag=0):
            i = bisect_right(doms, tag) - 1
            factor = factors[i]
            result = factor(obj, tag - doms[i])
            obj, tag = (result, 0) if len(factor.cod) == 1 else result
            return obj if len(cod) == 1 else (obj, tag + cods[i])
        return type(self)(inside, dom, cod)

    @classmethod
    def reindex(cls, phi, dom: Ty, cod: Ty, **params) -> Self:
        """
        The plumbing that moves a value of the summand ``tag`` of ``dom`` to
        the summand ``phi[tag]`` of ``cod`` without looking at it: every
        swap, permutation and merge of a disjoint union is one.

        Parameters:
            phi : The summand of ``cod`` of each summand of ``dom``.
            dom : The domain.
            cod : The codomain.
            params : The other arguments of the function, e.g. ``is_swap_of``.

        >>> X = Ty(int, str)
        >>> f = Function.reindex((1, 0), X, Ty(str, int))
        >>> assert f(1, 0) == (1, 1) and f("a", 1) == ("a", 0)
        """
        dom, cod = map(cls.ob.cast, (dom, cod))
        phi = tuple(phi)

        def inside(obj, tag=0):
            return obj if len(cod) == 1 else (obj, phi[tag])
        return cls(inside, dom, cod, **params)

    @classmethod
    @cache
    def swap(cls, x: Ty, y: Ty) -> Self:
        """
        Swap the tags of a disjoint union from `x @ y` to `y @ x`.

        Parameters:
            x : The list of types on the left.
            y : The list of types on the right.
        """
        x, y = map(cls.ob.cast, (x, y))
        phi = [len(y) + tag for tag in range(len(x))] + list(range(len(y)))
        return cls.reindex(phi, x @ y, y @ x, is_swap_of=(x, y))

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

    def inverse(self) -> Self:
        """
        The inverse of a swap, i.e. the swap the other way round: a function
        is no dagger category, and only a swap remembers its inverse.

        >>> X = Function.ob(int)
        >>> assert Function.swap(X, X @ X).inverse()(1, 2) == (1, 0)
        """
        if self.is_swap_of is None:
            raise ValueError(messages.ONLY_SWAP_INVERSE)
        return self.swap(*self.is_swap_of[::-1])

    def trace(self, n=1, left=False) -> Self:
        """
        The additive trace of a function, i.e. a ``while`` loop: an output
        in one of the last ``n`` summands of the codomain goes back in as an
        input in the matching summand of the domain, until it lands in
        another. A loop whose values cycle raises :class:`Divergence`, the
        value ⊥ of a loop that does not terminate, see :func:`fixed_point`.

        Parameters:
            n : The number of types to trace over.
            left : Whether to trace the first ``n`` types instead, see
                :meth:`~discopy.abc.SymmetricCategory.left_trace`.

        Example
        -------
        Halving until odd, from ``int`` to ``int`` through a loop on ``int``:

        >>> X = Ty(int)
        >>> f = Function(lambda x, tag: (x // 2, 1) if x % 2 == 0 else (x, 0),
        ...              X @ X, X @ X)
        >>> assert f.trace()(12) == 3
        >>> f.trace()(0)
        Traceback (most recent call last):
        ...
        discopy.python.function.Divergence: No fixed point from 0: \
the iterates cycle every 1 steps.
        """
        if n == 0:
            return self
        if left:
            return self.left_trace(n)
        dom, cod = self.dom[:-n], self.cod[:-n]

        def step(state):
            obj, tag = state
            if tag < len(cod):
                return state
            return self.apply(obj, tag - len(cod) + len(dom))

        def inside(obj, tag=0):
            obj, tag = fixed_point(step, self.apply(obj, tag))
            if tag >= len(cod):
                raise Divergence(messages.NO_FIXED_POINT.format(obj, 1))
            return obj if len(cod) == 1 else (obj, tag)
        return type(self)(inside, dom, cod)

    @classmethod
    def merge(cls, x: Ty, n=2) -> Self:
        """
        Merge :code:`n` copies of a list of types :code:`x` into one.

        Parameters:
            x : The list of types to merge.
            n : The number of copies.
        """
        x = cls.ob.cast(x)
        dom = x ** n
        return cls.reindex([tag % len(x) for tag in range(len(dom))], dom, x)

    @classmethod
    def twist(cls, dom: Ty) -> Self:
        """ The twist of a disjoint union is its identity. """
        return cls.id(dom)


Swap = Function.swap
Id = Function.id
Merge, Noise = Function.merge, Function.noise
