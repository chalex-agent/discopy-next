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

>>> x = Ty("x")
>>> f = Box("f", x, x)
>>> spherical = Equation(f.trace(left=True), f.trace())
>>> assert not spherical
>>> spherical.draw(doctest="docs/_static/feedback/spherical.svg")

.. image:: /_static/feedback/spherical.svg
    :align: center
"""

from __future__ import annotations

from discopy import cmap, feedback, hypergraph, messages, spacial
from discopy.abc import SpacialTracedCategory
from discopy.cat import factory, kappa_calculus
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire)
from discopy.spacial import (  # noqa: F401  pylint: disable=unused-import
    Equation)


@factory
class Ty(spacial.Ty, feedback.Ty):
    """
    A spacial feedback type: applied to a function, a term of this module.

    Example
    -------
    >>> x = Ty("x")
    >>> f = Box("f", x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(spacial.Nat, feedback.Nat, Ty):
    """
    A natural number ``n`` seen as a spacial feedback type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


@factory
class Diagram(spacial.Diagram, feedback.Diagram, SpacialTracedCategory):
    """
    A spacial feedback diagram is a spacial diagram and a feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> x = Ty("x")
    >>> f = Box("f", x, x)
    >>> assert isinstance(f.trace() >> f.trace(left=True), Diagram)
    """
    ob = Ty
    spherical = SpacialTracedCategory.spherical.failing(
        messages.FREE_SPHERICAL)


class Box(spacial.Box, feedback.Box, Diagram):
    """
    A spacial feedback box is a spacial box and a feedback box.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
        time_step (int) : The number of times the box has been delayed.

    Example
    -------
    >>> f = Box("f", Ty("x"), Ty("x"))
    >>> assert f.delay() == Box("f", Ty("x").d, Ty("x").d, time_step=1)
    """


class Sum(spacial.Sum, feedback.Sum, Box):
    """
    A spacial feedback sum is a spacial and a feedback sum.

    Example
    -------
    >>> f = Box("f", Ty("x"), Ty("x"))
    >>> assert (f + f).delay() == f.delay() + f.delay()
    """


class Functor(spacial.Functor, feedback.Functor):
    """
    A spacial feedback functor is a spacial functor and a feedback functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) : Map from atomic :class:`Ty` to
            :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain, :code:`Diagram` by default.

    Example
    -------
    >>> x = Ty("x")
    >>> f, g = Box("f", x, x), Box("g", x @ x, x @ x)
    >>> F = Functor({x: x @ x}, {f: g})
    >>> assert F(f.trace()) == g.trace(n=2)
    """
    dom = cod = Diagram


Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.functor_factory = Functor
Diagram.sum_factory = Sum
CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase, Variable, Constant, Application, Kappa, Let = (
    kappa_calculus(Diagram))


class TraceTerm(feedback.TraceTerm, TermBase):
    """
    The binding of a recursive variable in a spacial traced category, see
    :class:`~discopy.feedback.TraceTerm`.

    >>> x, u = Ty("x"), Ty("u")
    >>> f = Box("f", x @ u, x @ u)
    >>> term = u.trace(lambda w: Constant(f)(Variable("a", x), w))
    >>> assert isinstance(term, TraceTerm) and term.eval() == f.trace()
    """


TermBase.trace_factory = TraceTerm
Term = Variable | Constant | Application | Kappa | Let | TraceTerm


Bubble = Box.from_args
