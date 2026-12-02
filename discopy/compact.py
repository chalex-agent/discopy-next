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
from discopy.utils import BinaryBoxConstructor, deprecated_alias
from discopy.pivotal import (  # noqa: F401  pylint: disable=unused-import
    Wire)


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
    generator_factory = Wire
    __call__ = pivotal.Ty.__call__


@factory
class Nat(ribbon.Nat, feedback.symmetric.Nat, Ty):
    """
    A natural number ``n`` seen as a compact type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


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

    sum_factory: ClassVar[type["Sum"]]
    cup_factory: ClassVar[type["Cup"]]
    cap_factory: ClassVar[type["Cap"]]
    box_factory: ClassVar[type["Box"]]
    swap_factory: ClassVar[type["Swap"]]
    functor_factory: ClassVar[type["Functor"]]
    permutation_factory: ClassVar[type["Permutation"]]
    ob = Ty
    layer_factory = Layer
    plumbing_factory = None


for name in ("braid_factory", "twist_factory", "term_factory",
             "dagger_monoidality"):
    setattr(Diagram, name, vars(symmetric.Diagram)[name])
Ty.term_factory = Diagram.term_factory


# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Box(ribbon.Box, traced.Box, Diagram):
    """
    A compact box is a symmetric and ribbon box in a compact diagram.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
    """


class Cup(ribbon.Cup, Box):
    """
    A compact cup is a ribbon cup in a compact diagram.

    Parameters:
        left (Ty) : The atomic type.
        right (Ty) : Its adjoint.
    """


class Cap(ribbon.Cap, Box):
    """
    A compact cap is a ribbon cap in a compact diagram.

    Parameters:
        left (Ty) : The atomic type.
        right (Ty) : Its adjoint.
    """


class Permutation(traced.Permutation, Box):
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


class Swap(Permutation, traced.Swap, ribbon.Braid, BinaryBoxConstructor, Box):
    """
    A compact swap is a symmetric swap in a compact diagram.

    Parameters:
        left (Ty) : The type on the top left and bottom right.
        right (Ty) : The type on the top right and bottom left.
    """


class Sum(ribbon.Sum, traced.Sum, Box):
    """
    A compact sum is a sum of compact diagrams.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.
    """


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


class DualRail(symmetric.DualRail, ribbon.DualRail):
    """
    The functor sending a compact diagram to its dual rail encoding, i.e.
    :class:`symmetric.DualRail <discopy.symmetric.DualRail>` sending a
    :class:`Permutation` to the dual rail braids of its swaps, and
    :class:`ribbon.DualRail <discopy.ribbon.DualRail>` otherwise.

    >>> x, y, z = map(Ty, "xyz")
    >>> diagram = (Swap(x, y) @ z).to_braided()
    >>> assert [type(box) for box in diagram.boxes] == [ribbon.DualRailBraid]
    """
    dom = Diagram


CMap = cmap.CMap[Diagram]

Id = Diagram.id

Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.swap_factory = Swap
Diagram.functor_factory = Functor
Diagram.dual_rail_factory = DualRail
Diagram.permutation_factory = Permutation
Hypergraph = hypergraph.Hypergraph[Diagram]
Diagram.cup_factory, Diagram.cap_factory = Cup, Cap
Diagram.sum_factory = Sum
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


Bubble = Box.from_args
