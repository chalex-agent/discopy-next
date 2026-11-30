# -*- coding: utf-8 -*-

"""
The free symmetric closed category, i.e. a symmetric monoidal category with
exponentials, where left and right exponentials coincide:
``x << y == x ** y == y >> x``. It has no copy and no discard, see
:mod:`~discopy.closed.markov` for those.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Exp
    Diagram
    Box
    Eval
    Coeval
    Curry
    Swap
    Permutation
    Sum
    Functor
    Equation

Axioms
------
Currying on the left is currying on the right after a swap, which the free
category does not quotient by.

>>> x, y, z = map(Ty, "xyz")
>>> f = Box('f', x @ y, z)
>>> assert f.curry().cod == (Diagram.swap(y, x) >> f).curry(left=False).cod
>>> assert f.curry() != (Diagram.swap(y, x) >> f).curry(left=False)
"""

from __future__ import annotations

from functools import cached_property
from typing import ClassVar

from discopy import closed, cmap, hypergraph, messages, monoidal, symmetric
from discopy.abc import BalancedCategory, ClosedSymmetricCategory
from discopy.cat import factory
from discopy.utils import export, factory_name


class Wire(closed.monoidal.Wire):
    """ A symmetric closed object is a biclosed object. """


@factory
class Ty(closed.monoidal.Ty):
    """
    A symmetric closed type is a biclosed type where left and right
    exponentials coincide.

    >>> x, y = Ty('x'), Ty('y')
    >>> assert x << y == x ** y == y >> x

    Its terms, those of the linear lambda calculus, are not implemented: a
    type applied to a name or a function raises, see
    :mod:`~discopy.closed.markov` for the terms of a closed Markov category.

    >>> x('a')
    Traceback (most recent call last):
    ...
    NotImplementedError: A symmetric closed type has no terms yet, see \
discopy.closed.markov.
    """
    Atom = Wire

    def __call__(self, arg):
        raise NotImplementedError(messages.NO_SYMMETRIC_CLOSED_TERMS)


class Exp(Wire, closed.monoidal.Exp):
    """
    An exponential object in a symmetric closed category, called with
    ``**``, ``<<`` or ``>>`` alike.
    """
    ob = Ty

    @cached_property
    def name(self):  # pylint: disable=method-hidden  # deleted by __init__
        "The name of an exponential is its print, read when needed."
        return Exp.__str__(self)

    def show(self, base, exponent) -> str:
        return f"({exponent} >> {base})"

    def __repr__(self):
        return factory_name(type(self))\
            + f"({self.base!r}, {self.exponent!r})"


@factory
class Diagram(
        closed.monoidal.Diagram, symmetric.Diagram, ClosedSymmetricCategory,
        BalancedCategory):
    """
    A symmetric closed diagram is a biclosed diagram and a symmetric diagram.

    Parameters:
        inside(Layer) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    Box: ClassVar[type["closed.monoidal.Box"]]
    Functor: ClassVar[type["closed.monoidal.Functor"]]
    Swap: ClassVar[type["symmetric.Swap"]]
    Permutation: ClassVar[type["symmetric.Permutation"]]
    Curry: ClassVar[type["closed.monoidal.Curry"]]
    Eval: ClassVar[type["Eval"]]
    Coeval: ClassVar[type["Coeval"]]
    Sum: ClassVar[type["closed.monoidal.Sum"]]
    ob = Ty

    @classmethod
    def ev(cls, base: Ty, exponent: Ty, left: bool = True):
        if not exponent:
            return cls.id(base)
        return cls.Eval(exponent >> base, left=left)

    def to_drawing(self):
        return monoidal.Diagram.to_drawing(self, functor=Diagram.Functor)

    currying_symmetry = ClosedSymmetricCategory.currying_symmetry.failing(
        messages.FREE_CURRY)


@Diagram.extend
class Eval(closed.monoidal.Eval, Diagram.Box):
    """ The evaluation of an exponential type, on either side. """
    serialised_attrs = closed.monoidal.Eval.serialised_attrs + ("*", )
    drawing_name = "__call__"

    def __getnewargs__(self):
        """ The arguments of the constructor, which a pickle reads. """
        return self.x, self.left

    def __str__(self):
        """
        The name of the evaluation, with its side when it is on the right:
        an exponential of a closed category is on either side, so its type
        alone does not say which.

        >>> x, y = Ty('x'), Ty('y')
        >>> print(Eval(x << y, left=False))
        Eval(y >> x, left=False)
        """
        return self.name if self.left else self.name[:-1] + ", left=False)"


@Diagram.extend
class Coeval(closed.monoidal.Coeval, Diagram.Box):
    "The coevaluation of an exponential type, i.e. the dagger of an Eval."
    serialised_attrs = closed.monoidal.Coeval.serialised_attrs + ("*", )
    __getnewargs__ = Eval.__getnewargs__
    __str__ = Eval.__str__


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Ty.Under = Ty.Over = staticmethod(Exp)
Id = Diagram.id


class Equation(symmetric.Equation):
    """ The :class:`symmetric.Equation` of symmetric closed diagrams. """


Bubble = Diagram.Box.from_args

export(__name__)
