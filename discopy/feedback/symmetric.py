# -*- coding: utf-8 -*-

"""
The free symmetric feedback category, i.e. symmetric diagrams with feedback,
whose wires carry a time step, see :mod:`~discopy.feedback`. Their traces
satisfy the axioms of a symmetric traced category, up to the hypergraph of
each side: see :class:`Equation`.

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
    Permutation
    Swap
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor
    DualRail

Example
-------
>>> x = Ty('x')
>>> assert Equation(Swap(x, x).trace(), Id(x))

The wait, the small loop, is a primitive which a symmetric feedback category
equates to the big loop of the feedback of the swap: the free diagrams keep
the two apart, see
:meth:`~discopy.abc.SymmetricFeedbackCategory.wait_swap`.

>>> wait_swap = Equation(Wait(x), Swap(x, x.delay()).feedback())
>>> wait_swap.draw(doctest="docs/_static/feedback/wait.svg")

.. image:: /_static/feedback/wait.svg
    :align: center
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, messages, symmetric
from discopy.utils import BinaryBoxConstructor
from discopy.abc import (
    BalancedTracedCategory, SymmetricFeedbackCategory, TracedCategory)
from discopy.cat import factory, kappa_calculus
from discopy.feedback import balanced
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire, Tuple, wait)
from discopy.symmetric import (  # noqa: F401  pylint: disable=unused-import
    Equation)


@factory
class Ty(symmetric.Ty, balanced.Ty):
    """
    A symmetric feedback type: applied to a function, a term of this
    module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(symmetric.Nat, balanced.Nat, Ty):
    """
    A natural number ``n`` seen as a symmetric feedback type of length
    ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


class Layer(symmetric.Layer, feedback.Layer):
    """ A symmetric feedback layer is a symmetric layer that delays. """


@factory
class Diagram(
        symmetric.Diagram, balanced.Diagram, SymmetricFeedbackCategory):
    """
    A symmetric feedback diagram is a symmetric diagram and a balanced
    feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    layer_factory = Layer
    yanking = BalancedTracedCategory.yanking.modulo(
        symmetric.Diagram.to_hypergraph)
    trace_naturality_left = TracedCategory.trace_naturality_left
    trace_naturality_right = TracedCategory.trace_naturality_right
    trace_dinaturality_left = TracedCategory.trace_dinaturality_left
    trace_dinaturality_right = TracedCategory.trace_dinaturality_right
    trace_superposing_left = TracedCategory.trace_superposing_left
    trace_superposing_right = TracedCategory.trace_superposing_right
    spherical = BalancedTracedCategory.spherical

    wait_swap = SymmetricFeedbackCategory.wait_swap.failing(
        messages.FREE_WAIT_SWAP)


class Box(symmetric.Box, balanced.Box, Diagram):
    """
    A symmetric feedback box is a symmetric box and a balanced feedback box.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
        time_step (int) : The number of times the box has been delayed.
    """


class Permutation(symmetric.Permutation, Box):
    """ A permutation in a symmetric feedback diagram. """


class Swap(Permutation, symmetric.Swap, balanced.Braid, BinaryBoxConstructor,
           Box):
    """ A swap in a symmetric feedback diagram. """


class Sum(symmetric.Sum, balanced.Sum, Box):
    """ A symmetric feedback sum is a symmetric and a feedback sum. """


class Functor(symmetric.Functor, balanced.Functor):
    """
    A symmetric feedback functor is a symmetric and a feedback functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) : Map from atomic :class:`Ty` to
            :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain, :code:`Diagram` by default.
    """
    dom = cod = Diagram


class DualRail(symmetric.DualRail, balanced.DualRail):
    """ The dual rail encoding of a symmetric feedback diagram. """
    dom = Diagram


Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.functor_factory = Functor
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.sum_factory = Sum
Diagram.dual_rail_factory = DualRail
CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase, Variable, Constant, Application, Kappa, Let = (
    kappa_calculus(Diagram))


class TraceTerm(balanced.TraceTerm, TermBase):
    """
    The binding of a recursive variable in a symmetric traced category, see
    :class:`~discopy.feedback.TraceTerm`.

    >>> x, u = Ty('x'), Ty('u')
    >>> f = Box('f', x @ u, x @ u)
    >>> term = u.trace(lambda w: Constant(f)(Variable('a', x), w))
    >>> assert isinstance(term, TraceTerm) and term.eval() == f.trace()
    """


class FeedbackTerm(balanced.FeedbackTerm, TermBase):
    """
    The binding of a state in a symmetric feedback category, see
    :class:`~discopy.feedback.FeedbackTerm`.

    >>> x, s, u = map(Ty, "xsu")
    >>> f = Constant(Box('f', x @ s.d @ u.d, x @ s @ u))
    >>> term = (s @ u).feedback(lambda a, b, c: f(a, b, c), dom=x)
    >>> assert isinstance(term, FeedbackTerm)
    >>> assert term.alpha_eq(term.slide([1, 0])) and term.slide([1, 0]) != term
    """


TermBase.trace_factory = TraceTerm
TermBase.feedback_factory = FeedbackTerm
Term = Variable | Constant | Application | Kappa | Let | TraceTerm\
    | FeedbackTerm


Bubble = Box.from_args
