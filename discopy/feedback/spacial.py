# -*- coding: utf-8 -*-

"""
The free spacial feedback category, i.e. spacial diagrams with feedback,
whose wires carry a time step, see :mod:`~discopy.feedback`.

A spacial traced category is a planar traced category where scalars slide,
see :mod:`~discopy.spacial`, and where the left and the right trace of an
endomorphism are the same scalar, the spherical axiom, see
:cite:t:`Selinger10`: the loop goes round the back of the sphere from one
side of the diagram to the other.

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
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor

Axioms
------
The free diagrams keep the two traces apart, as two bubbles.

>>> X = Ty("X")
>>> f = Box("f", X, X)
>>> spherical = Equation(f.trace(left=True), f.trace())
>>> assert not spherical
>>> spherical.draw(doctest="docs/_static/feedback/spherical.svg")

.. image:: /_static/feedback/spherical.svg
    :align: center
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, messages, spacial
from discopy.abc import SpacialTracedCategory
from discopy.cat import category, kappa_calculus
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire)
from discopy.spacial import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.utils import export


@category
class Diagram(spacial.Diagram, feedback.Diagram, SpacialTracedCategory):
    """
    A spacial feedback diagram is a spacial diagram and a feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> assert isinstance(f.trace() >> f.trace(left=True), Diagram)
    """
    spherical = SpacialTracedCategory.spherical.failing(
        messages.FREE_SPHERICAL)


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm


Bubble = Diagram.Box.from_args

export(__name__)
