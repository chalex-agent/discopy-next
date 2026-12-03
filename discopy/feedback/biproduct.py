# -*- coding: utf-8 -*-

"""
The free biproduct feedback category, i.e. biproduct diagrams with feedback,
whose wires carry a time step: the traced biproduct categories of
:cite:t:`Selinger10` §6.4 with a delay, where a loop is data flow and
control flow at once.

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
    Matrix
    Permutation
    Swap
    Copy
    Discard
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
A running sum merges its input with its own output, delayed, then copies it
out and back:

>>> x = Ty('x')
>>> running_sum = (Merge(x) >> Copy(x)).trace()
>>> assert (running_sum.dom, running_sum.cod) == (x, x)
>>> assert Matrix(x, x, [[2]]).delay() == Matrix(x.d, x.d, [[2]])

Note
----
An :class:`~discopy.biproduct.Equation` compares the paths of a feedback
diagram as it does those of a biproduct diagram, a feedback, a trace and a
wait each being a box: the laws of feedback are declared failing, as in
:mod:`~discopy.feedback`, and so are those of the trace, which
:mod:`~discopy.feedback.markov` checks up to hypergraph, where a copy then a
merge is the identity rather than two paths. The hypergraph section, which
:mod:`~discopy.biproduct` declares failing on a spider with no legs, holds:
a feedback diagram goes round its hypergraph as a trace, the same on both
sides.
"""

from __future__ import annotations

from discopy.utils import BinaryBoxConstructor
from discopy import biproduct, feedback, messages, monoidal
from discopy.abc import TracedCategory
from discopy.biproduct import (  # noqa: F401  pylint: disable=unused-import
    Equation)
from discopy.cat import factory, kappa_calculus
from discopy.feedback import comarkov, markov, symmetric
from discopy.feedback import (  # noqa: F401  pylint: disable=unused-import
    Wire)


@factory
class Ty(biproduct.Ty, markov.Ty, comarkov.Ty):
    """
    A biproduct feedback type: applied to a function, a term of this module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(biproduct.Nat, markov.Nat, comarkov.Nat, Ty):
    """
    A natural number ``n`` seen as a biproduct feedback type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


class Layer(biproduct.Layer, markov.Layer, comarkov.Layer):
    """
    A biproduct feedback layer is a biproduct layer that delays.

    >>> x = Ty('x')
    >>> assert Layer(Copy(x), x).delay() == Layer(Copy(x.d), x.d)
    """


@factory
class Diagram(biproduct.Diagram, markov.Diagram, comarkov.Diagram):
    """
    A biproduct feedback diagram is a biproduct diagram and a Markov and a
    comarkov feedback diagram.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> loop = (Merge(x) >> f >> Copy(x)).trace()
    >>> assert Equation(loop >> Copy(x), Copy(x) >> loop @ loop)
    """
    ob = Ty
    layer_factory = Layer
    spider_factory = vars(biproduct.Diagram)["spider_factory"]
    hypergraph_section = monoidal.Diagram.hypergraph_section
    trace_naturality_left = TracedCategory.trace_naturality_left.failing(
        messages.OPAQUE_TRACE)
    trace_naturality_right = TracedCategory.trace_naturality_right.failing(
        messages.OPAQUE_TRACE)
    trace_dinaturality_left = TracedCategory.trace_dinaturality_left.failing(
        messages.OPAQUE_TRACE)
    trace_dinaturality_right = TracedCategory.trace_dinaturality_right.failing(
        messages.OPAQUE_TRACE)
    trace_superposing_left = TracedCategory.trace_superposing_left.failing(
        messages.OPAQUE_TRACE)
    trace_superposing_right = TracedCategory.trace_superposing_right.failing(
        messages.OPAQUE_TRACE)


class Box(biproduct.Box, markov.Box, comarkov.Box, Diagram):
    """
    A biproduct feedback box is a biproduct box and a feedback box.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
        time_step (int) : The number of times the box has been delayed.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> assert Equation(f.delay() >> Copy(x.d), Copy(x.d) >> f.d @ f.d)
    """
    serialised_attrs = markov.Box.serialised_attrs


class Matrix(biproduct.Matrix, Box):
    """
    A matrix of paths in a biproduct feedback diagram, which delays as its
    wires do.

    >>> x = Ty('x')
    >>> assert Matrix(x, x @ x, [[1, 1]]) == Diagram.copy(x)
    """
    serialised_attrs = biproduct.Matrix.serialised_attrs


Layer.plumbing = (monoidal.Ty, Matrix)


class Permutation(biproduct.Permutation, symmetric.Permutation, Box):
    """
    A permutation in a biproduct feedback diagram.

    >>> x, y = Ty('x'), Ty('y')
    >>> assert Permutation(x @ y, [1, 0]).rows == [[0, 1], [1, 0]]
    """


Matrix.register(Permutation)


class Swap(Permutation, biproduct.Swap, symmetric.Swap,
           BinaryBoxConstructor, Box):
    """
    A swap in a biproduct feedback diagram.

    >>> x, y = Ty('x'), Ty('y')
    >>> assert Swap(x, y).delay() == Swap(x.d, y.d)
    """


class Copy(biproduct.Copy, Matrix):
    """
    A copy in a biproduct feedback diagram.

    >>> x = Ty('x')
    >>> assert Copy(x).delay() == Copy(x.d)
    """


class Discard(biproduct.Discard, Copy):
    """
    A discard in a biproduct feedback diagram.

    >>> x = Ty('x')
    >>> assert Discard(x).dagger() == Noise(x)
    """


class Merge(biproduct.Merge, Matrix):
    """
    A merge in a biproduct feedback diagram.

    >>> x = Ty('x')
    >>> assert Merge(x).delay() == Merge(x.d)
    """


class Noise(biproduct.Noise, Merge):
    """
    A noise in a biproduct feedback diagram.

    >>> x = Ty('x')
    >>> loop = Box('f', x @ x, x @ x).trace()
    >>> assert Equation(Noise(x) >> loop, Noise(x))
    """


class Sum(biproduct.Sum, markov.Sum, comarkov.Sum, Box):
    """
    A biproduct feedback sum is a biproduct and a feedback sum.

    >>> x = Ty('x')
    >>> f, g = Box('f', x, x), Box('g', x, x)
    >>> assert Equation(f + g, Copy(x) >> f @ g >> Merge(x))
    """


class Functor(biproduct.Functor, markov.Functor, comarkov.Functor):
    """
    A biproduct feedback functor is a biproduct and a feedback functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) : Map from atomic :class:`Ty` to
            :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain, :code:`Diagram` by default.

    Example
    -------
    >>> x = Ty('x')
    >>> F = Functor({x: x @ x}, {})
    >>> assert F(Copy(x)) == Diagram.copy(x @ x)
    """
    dom = cod = Diagram


Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.functor_factory = Functor
Diagram.matrix_factory = Matrix
Diagram.cofunction_factory = Diagram.function_factory = Matrix
Diagram.copy_factory, Diagram.discard_factory = Copy, Discard
Diagram.merge_factory, Diagram.noise_factory = Merge, Noise
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.sum_factory = Sum
Id = Diagram.id

TermBase, Variable, Constant, Application, Kappa, Let = (
    kappa_calculus(Diagram))


class TraceTerm(markov.TraceTerm, comarkov.TraceTerm, TermBase):
    """
    The binding of a recursive variable in a traced biproduct category, see
    :class:`~discopy.feedback.TraceTerm`.

    >>> x, u = Ty('x'), Ty('u')
    >>> f = Box('f', x @ u, x @ u)
    >>> term = u.trace(lambda w: Constant(f)(Variable('a', x), w))
    >>> assert isinstance(term, TraceTerm) and term.eval() == f.trace()
    """


TermBase.trace_factory = TraceTerm
Term = Variable | Constant | Application | Kappa | Let | TraceTerm


Bubble = Box.from_args
