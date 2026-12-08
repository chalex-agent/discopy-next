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

>>> X = Ty("X")
>>> plus = Box("+", X @ X.delay(), X)
>>> running_sum = (plus >> Copy(X)).feedback()
>>> assert (running_sum.dom, running_sum.cod) == (X, X)

See :mod:`~discopy.dataflow` for the head and the tail of streams.
"""

from __future__ import annotations

from collections.abc import Callable
from inspect import signature

from discopy import cmap, feedback, hypergraph, markov, messages, monoidal
from discopy.cat import category, kappa_calculus
from discopy.feedback import symmetric
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire, Tuple, wait)
from discopy.markov import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.utils import export


@category
class Ty(markov.Ty, symmetric.Ty):
    """
    A markov feedback type: applied to a function, a term of this
    module.

    Example
    -------
    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> term = X(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """
    def fix(self, function: Callable) -> feedback.TraceTerm:
        """
        The traced fixpoint ``x = e`` of a Python function from ``x : X``,
        the value itself, to ``e``, of Hasegawa and Conway: the
        :class:`TraceTerm` whose body copies ``e``, once as its output and
        once fed back into ``x``. It has no stream, as no trace has one: a
        stream is defined by its guarded fixpoint, see :meth:`gfix`.

        Parameters:
            function : The function from a variable for each wire of this
                type to the expression.

        Example
        -------
        >>> x = Ty("x")
        >>> f = Constant(Box("f", x, x))
        >>> term = x.fix(lambda a: f(a))
        >>> print(term)
        x.fix(lambda a: f(a))
        >>> assert term.eval() == (Box("f", x, x) >> Diagram.copy(x)).trace()
        """
        return self.binder(function, self, self.TermBase.TraceTerm)

    def gfix(self, function: Callable) -> feedback.FeedbackTerm:
        """
        The guarded fixpoint ``x = e`` of a Python function from ``x : X.d``,
        the previous values of the stream, to ``e``, its next value: the
        :class:`FeedbackTerm` of no input whose body copies ``e``, once as
        its output and once as the next state.

        Parameters:
            function : The function from a variable for each wire of this
                type delayed to the expression.

        Example
        -------
        >>> X = Ty("X")
        >>> f = Constant(Box("f", X.d, X))
        >>> term = X.gfix(lambda a: f(a))
        >>> print(term)
        X.gfix(lambda a: f(a))
        >>> print(term.body)
        let(f(a), lambda y: (y, y))
        >>> Ty().gfix(lambda: Constant(Box("g", Ty(), X)))
        Traceback (most recent call last):
            ...
        ValueError: Expected the expression of the fixpoint of Ty() to be of \
that type, got X.
        """
        return self.binder(
            function, self.delay(), lambda state, body:
                self.TermBase.FeedbackTerm((), state, body))

    def binder(self, function: Callable, typ: Ty, factory: Callable):
        """
        The binder of a fixpoint, see :meth:`fix` and :meth:`gfix`: a
        variable of ``typ`` for each parameter of the function, over the
        body that copies its expression.

        >>> x = Ty("x")
        >>> f = Constant(Box("f", x, x))
        >>> term = x.binder(lambda a: f(a), x, TraceTerm)
        >>> assert term == x.fix(lambda a: f(a))
        >>> (x @ x).gfix(lambda a: f(a))
        Traceback (most recent call last):
            ...
        ValueError: Expected 2 variables, got 1
        """
        terms = self.TermBase
        names, wires = list(signature(function).parameters), terms.wires(typ)
        if len(names) != len(wires):
            raise ValueError(
                f"Expected {len(wires)} variables, got {len(names)}")
        variables = tuple(map(terms.Variable, names, wires))
        expression = terms.from_python(function(*variables))
        if expression.cod != self:
            raise ValueError(messages.NOT_FIXED.format(self, expression.cod))
        return factory(variables, feedback.copy_twice(expression))


class Layer(markov.Layer, symmetric.Layer):
    """ A Markov feedback layer is a Markov layer that delays. """


@category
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
    Layer = Layer

    @classmethod
    def Spider(cls, n_legs_in, n_legs_out, typ, phase=None):
        """
        The spiders of a Markov feedback category: the copies, with one leg
        in, and the traces of copies, with none, i.e. what tracing a copy back
        into its own input encodes to as a hypergraph.

        >>> X = Ty("X")
        >>> assert Diagram.Spider(0, 1, X) == Copy(X).trace(left=True)
        """
        if not n_legs_in and phase is None:
            return cls.copy(typ, n_legs_out + 1).trace(left=True)
        return super().Spider(n_legs_in, n_legs_out, typ, phase)


@Diagram.extend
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


Layer.plumbing = (monoidal.Ty, Diagram.Cofunction)


Diagram.Cofunction.register(Diagram.Permutation)


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id

TermBase = kappa_calculus(Diagram)


@TermBase.extend
class Let:
    """
    A Markov feedback statement, see :class:`~discopy.markov.Let`, whose
    variable is inlined only when it is not fed into a trace, see
    :meth:`~discopy.feedback.Let.contractible`.

    >>> from discopy.monoidal import let
    >>> x, u = Ty("x"), Ty("u")
    >>> f, g = Constant(Box("f", x, x)), Constant(Box("g", x @ u, x @ u))
    >>> term = let(f(Variable("a", x)), lambda b: u.trace(
    ...     lambda w: g(b, w)))
    >>> assert term.canonical_form() == term
    """
    @staticmethod
    def contractible(func, arg):
        return markov.Let.contractible(func, arg)\
            and not feedback.traced(func.body, func.head)


Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let | TermBase.TraceTerm\
    | TermBase.FeedbackTerm


Bubble = Box.from_args

export(__name__)
