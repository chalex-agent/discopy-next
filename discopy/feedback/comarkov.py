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
>>> x = Ty('x')
>>> assert Merge(x).delay() == Merge(x.d)
>>> assert Swap(x, x).trace().dom == x
"""

from __future__ import annotations

from discopy.utils import BinaryBoxConstructor
from discopy import cmap, comarkov, feedback, hypergraph, monoidal
from discopy.cat import factory, kappa_calculus
from discopy.comarkov import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.feedback import symmetric
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire, Tuple, wait)


@factory
class Ty(comarkov.Ty, symmetric.Ty):
    """
    A comarkov feedback type: applied to a function, a term of this
    module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(comarkov.Nat, symmetric.Nat, Ty):
    """
    A natural number ``n`` seen as a comarkov feedback type of length
    ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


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
    layer_factory = Layer


class Box(comarkov.Box, symmetric.Box, Diagram):
    """
    A comarkov feedback box is a comarkov box and a symmetric feedback box.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
        time_step (int) : The number of times the box has been delayed.
    """


class Function(comarkov.Function, Box):
    """
    A function in a comarkov feedback diagram.

    >>> x = Ty('x')
    >>> assert Function(x, [0, 0]) == Diagram.merge(x)
    """


Layer.plumbing = (monoidal.Ty, Function)


class Permutation(comarkov.Permutation, symmetric.Permutation, Box):
    """ A permutation in a comarkov feedback diagram. """


Function.register(Permutation)


class Swap(Permutation, comarkov.Swap, symmetric.Swap,
           BinaryBoxConstructor, Box):
    """ A swap in a comarkov feedback diagram. """


class Merge(comarkov.Merge, Function):
    """ A merge in a comarkov feedback diagram. """


class Noise(comarkov.Noise, Merge):
    """ A noise in a comarkov feedback diagram. """


class Sum(comarkov.Sum, symmetric.Sum, Box):
    """ A comarkov feedback sum is a comarkov and a feedback sum. """


class Functor(comarkov.Functor, symmetric.Functor):
    """
    A comarkov feedback functor is a comarkov and a feedback functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) : Map from atomic :class:`Ty` to
            :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain, :code:`Diagram` by default.
    """
    dom = cod = Diagram


Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.functor_factory = Functor
Diagram.merge_factory = Merge
Diagram.function_factory = Function
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.noise_factory = Noise
Diagram.sum_factory = Sum
CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase, Variable, Constant, Application, Kappa, Let = (
    kappa_calculus(Diagram))


class TraceTerm(symmetric.TraceTerm, TermBase):
    """
    The binding of a recursive variable in a comarkov traced category, see
    :class:`~discopy.feedback.TraceTerm`.

    >>> x, u = Ty('x'), Ty('u')
    >>> f = Box('f', x @ u, x @ u)
    >>> term = u.trace(lambda w: Constant(f)(Variable('a', x), w))
    >>> assert isinstance(term, TraceTerm) and term.eval() == f.trace()
    """


class FeedbackTerm(symmetric.FeedbackTerm, TermBase):
    """
    The binding of a state in a comonoid feedback category, see
    :class:`~discopy.feedback.FeedbackTerm`.

    >>> x, s = Ty('x'), Ty('s')
    >>> f = Box('f', x @ s.d, x @ s)
    >>> term = s.feedback(lambda a, t: Constant(f)(a, t), dom=x)
    >>> assert isinstance(term, FeedbackTerm) and term.eval() == f.feedback()
    """


TermBase.trace_factory = TraceTerm
TermBase.feedback_factory = FeedbackTerm
Term = Variable | Constant | Application | Kappa | Let | TraceTerm\
    | FeedbackTerm


Bubble = Box.from_args
