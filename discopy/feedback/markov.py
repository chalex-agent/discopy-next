# -*- coding: utf-8 -*-

"""
The free Markov feedback category, i.e. Markov diagrams with feedback, whose
wires carry a time step, interpreted as streams by :mod:`~discopy.stream`.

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
    Cofunction
    Permutation
    Swap
    Copy
    Discard
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor

Example
-------
A running sum feeds its output back, delayed, into its second input.

>>> x = Ty('x')
>>> plus = Box('+', x @ x.delay(), x)
>>> running_sum = (plus >> Copy(x)).feedback()
>>> assert (running_sum.dom, running_sum.cod) == (x, x)

See :mod:`~discopy.dataflow` for the head and the tail of streams.
"""

from __future__ import annotations

from discopy.utils import BinaryBoxConstructor
from discopy import cmap, feedback, hypergraph, markov, monoidal
from discopy.cat import factory, kappa_calculus
from discopy.feedback import symmetric
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire, Tuple, wait)
from discopy.markov import (  # noqa: F401  pylint: disable=unused-import
    Equation)


@factory
class Ty(markov.Ty, symmetric.Ty):
    """
    A markov feedback type: applied to a function, a term of this
    module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(markov.Nat, symmetric.Nat, Ty):
    """
    A natural number ``n`` seen as a markov feedback type of length
    ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


class Layer(markov.Layer, symmetric.Layer):
    """ A Markov feedback layer is a Markov layer that delays. """


@factory
class Diagram(markov.Diagram, symmetric.Diagram):
    """
    A Markov feedback diagram is a Markov diagram and a symmetric feedback
    diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    layer_factory = Layer

    @classmethod
    def spider_factory(cls, n_legs_in, n_legs_out, typ, phase=None):
        """
        The spiders of a Markov feedback category: the copies, with one leg
        in, and the traces of copies, with none, i.e. what tracing a copy back
        into its own input encodes to as a hypergraph.

        >>> x = Ty('x')
        >>> assert Diagram.spider_factory(0, 1, x) == Copy(x).trace(left=True)
        """
        if not n_legs_in and phase is None:
            return cls.copy(typ, n_legs_out + 1).trace(left=True)
        return super().spider_factory(n_legs_in, n_legs_out, typ, phase)


class Box(markov.Box, symmetric.Box, Diagram):
    """
    A Markov feedback box is a Markov box and a symmetric feedback box.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
        is_deterministic : Whether copying commutes with the box.
        is_affine : Whether discarding commutes with the box.
        time_step (int) : The number of times the box has been delayed.
    """
    serialised_attrs = markov.Box.serialised_attrs + ("time_step", )


class Cofunction(markov.Cofunction, Box):
    """
    A cofunction in a Markov feedback diagram.

    >>> x = Ty('x')
    >>> assert Cofunction(x, [0, 0]) == Diagram.copy(x)
    """


Layer.plumbing = (monoidal.Ty, Cofunction)


class Permutation(markov.Permutation, symmetric.Permutation, Box):
    """ A permutation in a Markov feedback diagram. """


Cofunction.register(Permutation)


class Swap(Permutation, markov.Swap, symmetric.Swap,
           BinaryBoxConstructor, Box):
    """ A swap in a Markov feedback diagram. """


class Copy(markov.Copy, Cofunction):
    """ A copy in a Markov feedback diagram. """


class Discard(markov.Discard, Copy):
    """ A discard in a Markov feedback diagram. """


class Sum(markov.Sum, symmetric.Sum, Box):
    """ A Markov feedback sum is a Markov and a feedback sum. """


class Functor(markov.Functor, symmetric.Functor):
    """
    A Markov feedback functor is a Markov and a feedback functor.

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
Diagram.copy_factory = Copy
Diagram.cofunction_factory = Cofunction
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.discard_factory = Discard
Diagram.sum_factory = Sum
CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase, Variable, Constant, Application, Kappa, Let = (
    kappa_calculus(Diagram))


class TraceTerm(symmetric.TraceTerm, TermBase):
    """
    The binding of a recursive variable in a Markov traced category, see
    :class:`~discopy.feedback.TraceTerm`.

    >>> x, u = Ty('x'), Ty('u')
    >>> f = Box('f', x @ u, x @ u)
    >>> term = u.trace(lambda w: Constant(f)(Variable('a', x), w))
    >>> assert isinstance(term, TraceTerm) and term.eval() == f.trace()
    """


class FeedbackTerm(symmetric.FeedbackTerm, TermBase):
    """
    The binding of a state in a Markov feedback category, see
    :class:`~discopy.feedback.FeedbackTerm`.

    A state can be copied and discarded, e.g. that of a Mealy machine which
    outputs the sum of its inputs so far, and adds the next one to it:

    >>> x = Ty('x')
    >>> add = Constant(Box('add', x @ x.d, x))
    >>> term = x(lambda a: x.feedback(lambda b, t: (add(b, t), add(b, t)))(a))
    >>> assert isinstance(term.body.func, FeedbackTerm)
    >>> assert term.eval().to_term().alpha_eq(term)
    """


TermBase.trace_factory = TraceTerm
TermBase.feedback_factory = FeedbackTerm
Term = Variable | Constant | Application | Kappa | Let | TraceTerm\
    | FeedbackTerm


Bubble = Box.from_args
