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

    Layer
    Diagram
    Box
    Cofunction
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
>>> x = Ty('x')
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
    Wire, Ty)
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
    ob = Ty
    Layer = Layer

    @classmethod
    def Spider(cls, n_legs_in, n_legs_out, typ, phase=None):
        """
        The spiders of a comarkov feedback category: the merges, with one leg
        out, and the traces of merges, with none, i.e. what tracing a merge
        back into its own output encodes to as a hypergraph, the mirror of
        :meth:`~discopy.feedback.markov.Diagram.Spider`.

        >>> from discopy.feedback.comarkov import Merge
        >>> x = Ty('x')
        >>> assert Diagram.Spider(1, 0, x) == Merge(x).trace(left=True)
        """
        if not n_legs_out and phase is None:
            return cls.merge(typ, n_legs_in + 1).trace(left=True)
        return super().Spider(n_legs_in, n_legs_out, typ, phase)


Layer.plumbing = (monoidal.Ty, Diagram.Cofunction)


Diagram.Cofunction.register(Diagram.Permutation)


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa


Bubble = Diagram.Box.from_args

export(__name__)
