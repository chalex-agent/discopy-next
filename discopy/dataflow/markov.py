# -*- coding: utf-8 -*-

"""
The free Markov dataflow category, i.e. Markov feedback diagrams whose wires
carry streams with a head and a tail, see :mod:`~discopy.dataflow`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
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
    Head
    Tail
    FollowedBy
    Sum
    Functor

Random walk
-----------
A random walk is a feedback loop: start at ``0`` and then add a random step.

>>> x = Ty('x')
>>> zero = Box('0', Ty(), x.head)
>>> rand = Box('rand', Ty(), x)
>>> plus = Box('+', x @ x, x)
>>> walk = (rand.delay() @ x.delay() >> zero @ plus.delay()
...         >> FollowedBy(x) >> Copy(x)).feedback()
>>> walk.draw(doctest="docs/_static/dataflow/feedback-random-walk.svg")

.. image:: /_static/dataflow/feedback-random-walk.svg
    :align: center

Fibonacci
---------
We can define the Fibonacci sequence as a dataflow diagram, interpreted in
the category of streams of python types and functions.

>>> from discopy import python, stream
>>> from discopy.markov import Equation

>>> X = Ty('X')
>>> fby, wait = FollowedBy(X), Swap(X, X.d).feedback()
>>> zero, one = Box('zero', Ty(), X.head), Box('one', Ty(), X.head)
>>> copy, plus = Copy(X), Box('plus', X @ X, X)

>>> @Diagram.feedback
... @Diagram.from_callable(X.d, X @ X)
... def fib(x):
...     y = fby(zero(), plus.d(fby.d(one.d(), wait.d(x)), x))
...     return (y, y)

>>> fib_ = (copy.d >> one.d @ wait.d @ X.d
...                >> fby.d @ X.d
...                >> plus.d
...                >> zero @ X.d
...                >> fby >> copy).feedback()
>>> assert Equation(fib.arg, fib_.arg)
>>> fib_.draw(wire_labels=False, figsize=(5, 5),
...           doctest="docs/_static/dataflow/fibonacci-feedback.svg")

.. image:: /_static/dataflow/fibonacci-feedback.svg
    :align: center

>>> cod = stream.Stream[python.Function]
>>> F = Functor(
...     ob_map={X: int},
...     ar_map={zero: cod.singleton(python.Function(lambda: 0, (), int)),
...         one: cod.singleton(python.Function(lambda: 1, (), int)),
...         plus: lambda x, y: x + y}, cod=cod)
>>> assert F(fib).unroll(9).now()[:10] == (0, 1, 1, 2, 3, 5, 8, 13, 21, 34)

The same in the category of streams of python types and probabilistic
functions gives the random walk:

>>> from random import choice, seed; seed(420)
>>> rand = Box('rand', Ty(), X)
>>> F.ar_map[rand] = lambda: choice([-1, +1])

>>> @Diagram.feedback
... @Diagram.from_callable(X.d, X @ X)
... def walk(x):
...     x = plus.d(rand.d(), x)
...     x = fby(zero(), x)
...     return (x, x)

>>> walk.draw(wire_labels=False, figsize=(5, 5),
...           doctest="docs/_static/dataflow/random-walk-feedback.svg")

.. image:: /_static/dataflow/random-walk-feedback.svg
    :align: center

>>> assert F(walk).unroll(9).now()[:10] == (0, -1, 0, 1, 2, 1, 0, -1, 0, 1)
>>> assert F(walk).unroll(9).now()[:10] == (0, -1, -2, -1, 0, 1, 0, 1, 2, 1)
>>> assert F(walk).unroll(9).now()[:10] == (0, -1, 0, 1, 0, 1, 0, -1, 0, -1)
"""

from __future__ import annotations

from discopy.utils import BinaryBoxConstructor
from discopy import feedback, messages, stream
from discopy.abc import (
    DaggerDataflowCategory, DataflowCategory, SymmetricCategory,
    SymmetricFeedbackCategory)
from discopy.cat import factory, kappa_calculus
from discopy.dataflow import symmetric
# pylint: disable-next=unused-import
from discopy.dataflow.symmetric import (  # noqa: F401
    Wire, HeadOb, TailOb)
from discopy.feedback import markov
from discopy.markov import (  # noqa: F401  pylint: disable=unused-import
    Diagram as MarkovDiagram, Equation)


@factory
class Ty(markov.Ty, symmetric.Ty):
    """
    A Markov dataflow type: applied to a function, a term of this module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Diagram(markov.Diagram, symmetric.Diagram):
    """
    A Markov dataflow diagram is a Markov feedback diagram and a symmetric
    dataflow diagram, whose stream is one of Markov diagrams. Its first step
    can discard the memory it writes, so the laws of
    :class:`~discopy.abc.DataflowCategory` hold of its streams on delayed
    feedbacks too, rather than on the diagrams of the symmetric rules only.
    An undelayed trace has no stream, see :meth:`symmetric.Diagram.to_stream
    <discopy.dataflow.symmetric.Diagram.to_stream>`. A copy has no dagger, so
    the head and the tail commute with the dagger on the diagrams of the
    symmetric rules.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    stream_factory = stream.Stream[MarkovDiagram]
    (head_monoidality, tail_monoidality, head_idempotence, tail_of_head,
     head_of_delay, tail_of_delay, followed_by_naturality) = (
            law.modulo(symmetric.up_to_streams).weaken(
                within=SymmetricFeedbackCategory)
            for law in (
                DataflowCategory.head_monoidality,
                DataflowCategory.tail_monoidality,
                DataflowCategory.head_idempotence,
                DataflowCategory.tail_of_head,
                DataflowCategory.head_of_delay,
                DataflowCategory.tail_of_delay,
                DataflowCategory.followed_by_naturality))
    followed_by_naturality = followed_by_naturality.failing(
        messages.FOLLOWED_BY_OF_A_DELAY)
    head_dagger, tail_dagger = (
        law.weaken(within=SymmetricCategory) for law in (
            DaggerDataflowCategory.head_dagger,
            DaggerDataflowCategory.tail_dagger))


class Box(markov.Box, symmetric.Box, Diagram):
    """
    A Markov dataflow box is a Markov feedback box and a symmetric dataflow
    box.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
        is_deterministic : Whether copying commutes with the box.
        is_affine : Whether discarding commutes with the box.
        time_step (int) : The number of times the box has been delayed.
    """


class Cofunction(markov.Cofunction, Box):
    """
    A cofunction in a Markov dataflow diagram.

    >>> x = Ty('x')
    >>> assert Cofunction(x, [0, 0]) == Diagram.copy(x)
    """


class Permutation(markov.Permutation, symmetric.Permutation, Box):
    """ A permutation in a Markov dataflow diagram. """


Cofunction.register(Permutation)


class Swap(Permutation, markov.Swap, symmetric.Swap,
           BinaryBoxConstructor, Box):
    """ A swap in a Markov dataflow diagram. """


class Copy(markov.Copy, Cofunction):
    """ A copy in a Markov dataflow diagram. """


class Discard(markov.Discard, Copy):
    """ A discard in a Markov dataflow diagram. """


class Sum(markov.Sum, symmetric.Sum, Box):
    """ A sum of Markov dataflow diagrams. """


class Head(symmetric.Head, Box):
    """ The head of a Markov dataflow diagram. """


class Tail(symmetric.Tail, Box):
    """ The tail of a Markov dataflow diagram. """


class FollowedBy(symmetric.FollowedBy, Box):
    """ The followed-by of a type in Markov dataflow diagrams. """


class Functor(markov.Functor, symmetric.Functor):
    """
    A Markov dataflow functor is a Markov feedback functor and a symmetric
    dataflow functor.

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
Diagram.head_factory, Diagram.tail_factory = Head, Tail
Diagram.followed_by_factory = FollowedBy
Hypergraph = symmetric.Hypergraph[Diagram]
for law in (
        "dagger_involution", "dagger_contravariance", "dagger_monoidality"):
    setattr(Hypergraph, law, getattr(Hypergraph, law).inapplicable(
        messages.MARKOV_HAS_NO_DAGGER))
Id = Diagram.id

TermBase, Variable, Constant, Application, Kappa = kappa_calculus(Diagram)
Term = Variable | Constant | Application | Kappa
