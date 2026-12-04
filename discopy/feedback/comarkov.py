# -*- coding: utf-8 -*-

"""
The free comarkov feedback category, i.e. comarkov diagrams with feedback,
whose wires carry a time step, the dual of :mod:`~discopy.feedback.markov`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Layer
    Diagram
    Box
    Function
    Permutation
    Swap
    Merge
    Noise
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor

Example
-------
>>> x = Ty("x")
>>> assert Merge(x).delay() == Merge(x.d)
>>> assert Swap(x, x).trace().dom == x
"""

from __future__ import annotations

from discopy import cmap, comarkov, hypergraph, monoidal
from discopy.cat import factory, kappa_calculus
from discopy.comarkov import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.feedback import symmetric
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire, Tuple, wait)
from discopy.utils import export


class Layer(comarkov.Layer, symmetric.Layer):
    """ A comarkov feedback layer is a comarkov layer that delays. """


@factory
class Diagram(comarkov.Diagram, symmetric.Diagram):
    """
    A comarkov feedback diagram is a comarkov diagram and a symmetric
    feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    Layer = Layer


Layer.plumbing = (monoidal.Ty, Diagram.Function)


Diagram.Function.register(Diagram.Permutation)


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm


Bubble = Diagram.Box.from_args

export(__name__)
