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
    Layer
    BraidWord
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

>>> x = Ty("x")
>>> assert Braid(x, x).trace() != Twist(x) and Braid(x, x).trace().dom == x
>>> assert Braid(x, x).delay() == Braid(x.d, x.d)
"""

from __future__ import annotations

from discopy import (
    balanced, braided, cmap, feedback, hypergraph, messages, monoidal)
from discopy.abc import BalancedTracedCategory
from discopy.balanced import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.cat import factory, kappa_calculus
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire, Tuple, wait)
from discopy.utils import export


class Layer(feedback.Layer, braided.Layer):
    """
    A balanced feedback layer is a feedback layer whose plumbing is a
    :class:`BraidWord` when it braids its wires.

    >>> x, y, z = map(Ty, "xyz")
    >>> assert Layer(BraidWord(x @ y, [1]), z)\\
    ...     == Layer(BraidWord(x @ y @ z, [1]))
    >>> assert Layer.is_plumbing_box(BraidWord(x @ y, [1]))
    """


@factory
class Diagram(balanced.Diagram, feedback.Diagram, BalancedTracedCategory):
    """
    A balanced feedback diagram is a balanced diagram and a feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    Layer = Layer
    yanking = BalancedTracedCategory.yanking.failing(messages.FREE_YANKING)
    spherical = BalancedTracedCategory.spherical.failing(
        messages.FREE_SPHERICAL)


Layer.plumbing = (monoidal.Ty, Diagram.BraidWord)


class DualRailBraid(balanced.DualRailBraid, Diagram.Box):
    """ A dual rail braid in a balanced feedback diagram. """


class DualRailTwist(balanced.DualRailTwist, Diagram.Box):
    """ A dual rail twist in a balanced feedback diagram. """


@Diagram.extend
class DualRail(balanced.DualRail, Diagram.Functor):
    """
    The dual rail encoding of a balanced feedback diagram, which lands in
    balanced feedback diagrams, so that a trace has somewhere to go.

    >>> z = Ty("z")
    >>> g = Box("g", z @ z, z @ z)
    >>> rails = balanced.double_rail(z @ z)
    >>> assert g.trace().to_braided() == Box("g", rails, rails).trace(n=2)
    """
    cod = Diagram
    DualRailTwist = DualRailTwist
    DualRailBraid = DualRailBraid


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm


Bubble = Diagram.Box.from_args

export(__name__)
