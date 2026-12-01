# -*- coding: utf-8 -*-

"""
The free compact category, i.e. diagrams with swaps, cups and caps.

A compact diagram is a symmetric closed diagram, see
:mod:`~discopy.closed.symmetric`, with internal hom ``x ⊸ y = x* @ y``: its
evaluation and currying are the cups and caps of :mod:`~discopy.rigid`.

>>> from discopy import closed
>>> x, y, z = map(Ty, "xyz")
>>> f = Box('f', x @ y, z)
>>> assert isinstance(f, closed.symmetric.Diagram)
>>> assert f.curry() == x @ Cap(y, y.l) >> f @ y.l
>>> assert Diagram.ev(z, y) == z @ Cup(y.l, y)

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
    Cup
    Cap
    Swap
    Permutation
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor
    DualRail
    Equation

Axioms
------

>>> x, y = Ty('x'), Ty('y')

Snake equations
===============

>>> snake = Equation(Id(x.l).transpose(left=True), Id(x), Id(x.r).transpose())
>>> assert snake
>>> snake.draw(doctest="docs/_static/compact/snake.svg")

.. image:: /_static/compact/snake.svg
    :align: center

Yanking
=======
a.k.a. Reidemeister move 1

>>> cap_yanking = Equation(Cap(x, x.r) >> Swap(x, x.r), Cap(x.r, x))
>>> cup_yanking = Equation(Swap(x, x.r) >> Cup(x.r, x), Cup(x, x.r))
>>> assert cap_yanking and cup_yanking
>>> Equation(cap_yanking, cup_yanking, symbol='', space=1).draw(
...     doctest="docs/_static/compact/yanking_cup_and_cap.svg")

.. image:: /_static/compact/yanking_cup_and_cap.svg
    :align: center

Coherence
=========

>>> assert Equation(Diagram.caps(x @ y, y.r @ x.r),
...     Cap(x, x.r) @ Cap(y, y.r) >> x @ Diagram.swap(x.r, y @ y.r))
"""

from typing import ClassVar

# pylint: disable=inconsistent-mro  # astroid misreads the MRO, C3 does not

from discopy import (
    symmetric, ribbon, pivotal, feedback, cmap, hypergraph,
    interaction)
from discopy.abc import (
    BalancedTracedCategory, CompactCategory, DaggerMonoidalCategory,
    RigidCategory, SymmetricCategory, TracedCategory)
from discopy.cat import factory
from discopy.feedback.closed import symmetric as traced
from discopy.utils import export, deprecated_alias
from discopy.pivotal import Wire


@factory
class Ty(ribbon.Ty, traced.Ty):
    """
    A compact type is a pivotal type and a symmetric closed feedback type,
    as a compact diagram is a pivotal diagram and a traced one.

    >>> from discopy import closed
    >>> x = Ty('x')
    >>> assert isinstance(x, closed.symmetric.Ty)
    >>> assert isinstance(Diagram.id(x), closed.symmetric.Diagram)

    Its terms are those of a biclosed type, applied to a name or a function.
    """
    Atom = Wire
    __call__ = pivotal.Ty.__call__


@factory
class Nat(ribbon.Nat, feedback.symmetric.Nat, Ty):
    """
    A natural number ``n`` seen as a compact type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.Nat = Nat


class Layer(feedback.symmetric.Layer, pivotal.Layer):
    """ A compact layer with permutation plumbing and rigid rotation. """


@factory
# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Diagram(ribbon.Diagram, traced.Diagram, CompactCategory):
    """
    A compact diagram is a ribbon diagram and a symmetric closed feedback
    diagram.

    Parameters:
        inside(Layer) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    # A hypergraph is faithful from symmetric categories on.
    snake_equations = CompactCategory.snake_equations
    transpose_contravariance = CompactCategory.transpose_contravariance
    pivotality = CompactCategory.pivotality
    currying_symmetry = CompactCategory.currying_symmetry
    currying_left = CompactCategory.currying_left
    currying_right = CompactCategory.currying_right
    currying_eta_left = CompactCategory.currying_eta_left
    currying_eta_right = CompactCategory.currying_eta_right
    currying_naturality_left = CompactCategory.currying_naturality_left
    currying_naturality_right = CompactCategory.currying_naturality_right
    trace_naturality_left = TracedCategory.trace_naturality_left
    trace_naturality_right = TracedCategory.trace_naturality_right
    trace_dinaturality_left = TracedCategory.trace_dinaturality_left
    trace_dinaturality_right = TracedCategory.trace_dinaturality_right
    trace_superposing_left = TracedCategory.trace_superposing_left
    trace_superposing_right = TracedCategory.trace_superposing_right

    Sum: ClassVar[type["symmetric.Sum"]]
    Cup: ClassVar[type["ribbon.Cup"]]
    Cap: ClassVar[type["ribbon.Cap"]]
    Box: ClassVar[type["symmetric.Box"]]
    Swap: ClassVar[type["symmetric.Swap"]]
    Functor: ClassVar[type["Functor"]]
    Permutation: ClassVar[type["Permutation"]]
    ob = Ty
    Layer = Layer


for name in ("Braid", "Twist", "TermBase", "dagger_monoidality"):
    setattr(Diagram, name, vars(symmetric.Diagram)[name])
Ty.TermBase = Diagram.TermBase


@Diagram.extend
class Permutation(traced.Permutation, Diagram.Box):
    """
    A compact permutation is a symmetric permutation in a compact category.

    Parameters:
        dom (Ty) : The domain, i.e. the wires to permute.
        perm : The permutation as a :class:`finset.Permutation` or a list.
    """
    def rotate(self, left=False):
        dom = self.cod.l if left else self.cod.r
        return type(self)(dom, self.perm.rotate())

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))


@Diagram.extend
class Functor(traced.Functor, ribbon.Functor):
    """
    A compact functor is both a symmetric functor and a ribbon functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) :
            Map from atomic :class:`Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain of the functor.
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, (symmetric.Swap, symmetric.Permutation)):
            return symmetric.Functor.__call__(self, other)
        return ribbon.Functor.__call__(self, other)


CMap = cmap.CMap[Diagram]

Id = Diagram.id

Hypergraph = hypergraph.Hypergraph[Diagram]
Diagram.yanking = BalancedTracedCategory.yanking.modulo(Diagram.to_hypergraph)
interaction.Diagram[Diagram].dagger_involution_rigid\
    = DaggerMonoidalCategory.dagger_involution.weaken(within=RigidCategory)
interaction.Diagram[Diagram].dagger_contravariance_rigid\
    = DaggerMonoidalCategory.dagger_contravariance.weaken(within=RigidCategory)
interaction.Diagram[Diagram].dagger_monoidality_symmetric\
    = DaggerMonoidalCategory.dagger_monoidality.weaken(
        within=SymmetricCategory)


class Equation(symmetric.Equation):
    """ The :class:`symmetric.Equation` of compact diagrams. """
    up_to = staticmethod(Diagram.to_hypergraph)


__getattr__ = deprecated_alias(__name__, {"Ob": "Wire"})


Bubble = Diagram.Box.from_args

export(__name__)
