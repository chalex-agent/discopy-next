# -*- coding: utf-8 -*-

"""
The free balanced feedback category, i.e. balanced diagrams with feedback,
whose wires carry a time step, see :mod:`~discopy.feedback`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Diagram
    Box
    Braid
    Twist
    DualRailBraid
    DualRailTwist
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor
    DualRail

Note
----
Not every balanced category embeds faithfully into a traced one (see the
`nLab`_), but the free balanced category does have the cancellation property
and embeds faithfully into the free balanced traced category.

.. _nLab: https://ncatlab.org/nlab/show/traced+monoidal+category

The trace of a braid is not its twist on the nose, and a braid delays as
its wires do.

>>> x = Ty('x')
>>> assert Braid(x, x).trace() != Twist(x) and Braid(x, x).trace().dom == x
>>> assert Braid(x, x).delay() == Braid(x.d, x.d)
"""

from __future__ import annotations

from discopy import balanced, cmap, feedback, hypergraph, messages
from discopy.abc import BalancedTracedCategory
from discopy.balanced import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.cat import factory, kappa_calculus
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire, Layer)
from discopy.utils import export


@factory
class Ty(balanced.Ty, feedback.Ty):
    """
    A balanced feedback type: applied to a function, a term of this
    module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(balanced.Nat, feedback.Nat, Ty):
    """
    A natural number ``n`` seen as a balanced feedback type of length
    ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.Nat = Nat


@factory
class Diagram(balanced.Diagram, feedback.Diagram, BalancedTracedCategory):
    """
    A balanced feedback diagram is a balanced diagram and a feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    Layer = Layer
    yanking = BalancedTracedCategory.yanking.failing(messages.FREE_YANKING)


class DualRailBraid(balanced.DualRailBraid, Diagram.Box):
    """ A dual rail braid in a balanced feedback diagram. """


class DualRailTwist(balanced.DualRailTwist, Diagram.Box):
    """ A dual rail twist in a balanced feedback diagram. """


@Diagram.extend
class DualRail(balanced.DualRail, Diagram.Functor):
    """
    The dual rail encoding of a balanced feedback diagram, which lands in
    balanced feedback diagrams, so that a trace has somewhere to go.

    >>> z = Ty('z')
    >>> g = Box('g', z @ z, z @ z)
    >>> rails = balanced.double_rail(z @ z)
    >>> assert g.trace().to_braided() == Box('g', rails, rails).trace(n=2)
    """
    cod = Diagram
    DualRailTwist = DualRailTwist
    DualRailBraid = DualRailBraid


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa


Bubble = Diagram.Box.from_args

export(__name__)
