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
from discopy.testable import values
from discopy.utils import assert_isinstance
from discopy.python import finset, function
from discopy.python.function import Ty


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
        The additive trace of a function.

        Parameters:
            n : The number of types to trace over.
            left : Whether to trace the first ``n`` types instead, see
                :meth:`~discopy.abc.SymmetricCategory.left_trace`.
        """
        if n == 0:
            return self
        if left:
            return self.left_trace(n)
        dom, cod = self.dom[:-n], self.cod[:-n]

        def inside(obj, tag=0):
            run_at_least_once = True
            while run_at_least_once or tag >= len(cod):
                if not run_at_least_once:
                    tag = tag - len(cod) + len(dom)
                run_at_least_once = False
                result = self(obj, tag)
                obj, tag = (result, 0) if len(self.cod) == 1 else result
            return obj if len(cod) == 1 else result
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
        return cls.reindex(
            [tag % len(x) for tag in range(n * len(x))], x ** n, x)

    @classmethod
    def twist(cls, dom: Ty) -> Self:
        """ The twist of a disjoint union is its identity. """
        return cls.id(dom)


Swap = Function.swap
Id = Function.id
Merge, Noise = Function.merge, Function.noise
