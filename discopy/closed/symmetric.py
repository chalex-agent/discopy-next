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

>>> X, Y, Z = map(Ty, "XYZ")
>>> f = Box("f", X @ Y, Z)
>>> assert f.curry().cod == (Diagram.swap(Y, X) >> f).curry(left=False).cod
>>> assert f.curry() != (Diagram.swap(Y, X) >> f).curry(left=False)
"""

from __future__ import annotations

from functools import cached_property
from typing import ClassVar

from discopy import closed, cmap, hypergraph, messages, monoidal, symmetric
from discopy.abc import (
    ClosedSymmetricCategory, CommutativeResiduatedMonoid,
    DaggerMonoidalCategory)
from discopy.cat import category, Structural
from discopy.utils import export, factory_name


class Wire(closed.monoidal.Wire):
    """ A symmetric closed object is a biclosed object. """


@category
class Ty(
        closed.monoidal.Ty, symmetric.Ty, CommutativeResiduatedMonoid):
    """
    A symmetric closed type is a biclosed type where left and right
    exponentials coincide.

    >>> X, Y = map(Ty, "XY")
    >>> assert X << Y == X ** Y == Y >> X

    Its terms, those of the linear lambda calculus, are not implemented: a
    type applied to a name or a function raises, see
    :mod:`~discopy.closed.markov` for the terms of a closed Markov category.

    >>> X("a")
    Traceback (most recent call last):
    ...
    NotImplementedError: A symmetric closed type has no terms yet, see \
discopy.closed.markov.
    """
    Atom = Wire

    def __call__(self, arg):
        raise NotImplementedError(messages.NO_SYMMETRIC_CLOSED_TERMS)


@Ty.extend
class Nat:
    """
    A natural number as a symmetric closed type, which has no exponential,
    see :class:`~discopy.abc.CommutativeResiduatedMonoid`.
    """
    exponential_symmetry = CommutativeResiduatedMonoid.exponential_symmetry\
        .failing(messages.NAT_EXPONENTIAL)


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


@category
class Diagram(
        closed.monoidal.Diagram, symmetric.Diagram, ClosedSymmetricCategory):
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
    Sum: ClassVar[type["closed.monoidal.Sum"]]
    ob = Ty

    @classmethod
    def ev(cls, base: Ty, exponent: Ty, left: bool = True):
        if not exponent:
            return cls.id(base)
        return cls.Eval(exponent >> base, left=left)

    def to_drawing(self):
        return monoidal.Diagram.to_drawing(self, functor=self.Functor)

    currying_symmetry = ClosedSymmetricCategory.currying_symmetry.failing(
        messages.FREE_CURRY)


@Diagram.extend
class Eval(Structural, closed.monoidal.Eval, Diagram.Box):
    """ The evaluation of an exponential type, on either side. """
    serialised_attrs = closed.monoidal.Eval.serialised_attrs + ("*", )

    def __str__(self):
        """
        The name of the evaluation, with its side when it is on the right:
        an exponential of a closed category is on either side, so its type
        alone does not say which.

        >>> X, Y = map(Ty, "XY")
        >>> print(Eval(X << Y, left=False))
        Eval(Y >> X, left=False)
        """
        return self.name if self.left else self.name[:-1] + ", left=False)"


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
for law in (
        "dagger_involution", "dagger_contravariance", "dagger_monoidality"):
    setattr(Hypergraph, law, getattr(DaggerMonoidalCategory, law).failing(
        messages.CURRY_HAS_NO_DAGGER))
Ty.Under = Ty.Over = staticmethod(Exp)
Id = Diagram.id


class Equation(symmetric.Equation):
    """ The :class:`symmetric.Equation` of symmetric closed diagrams. """


Bubble = Diagram.Box.from_args

export(__name__)
