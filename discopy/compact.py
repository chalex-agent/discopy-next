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
    Brauer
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

from __future__ import annotations

from typing import ClassVar

# pylint: disable=inconsistent-mro  # astroid misreads the MRO, C3 does not

from discopy import (
    balanced, symmetric, ribbon, pivotal, feedback, cmap, hypergraph,
    interaction, monoidal, rewrite, rigid)
from discopy.abc import (
    BalancedTracedCategory, CompactCategory, DaggerMonoidalCategory,
    RigidCategory, SymmetricCategory, TracedCategory)
from discopy.cat import factory
from discopy.feedback.closed import symmetric as traced
from discopy.utils import (
    BinaryBoxConstructor, classproperty, deprecated_alias, from_tree)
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
    brauer_factory: ClassVar[type["Brauer"]]
    layer_factory = Layer
    plumbing_factory = classproperty(lambda cls: cls.brauer_factory)


for name in ("braid_factory", "twist", "twist_factory", "term_factory",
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


class Brauer(pivotal.TemperleyLieb, Box):
    """
    An oriented Brauer diagram, i.e. a morphism of the free compact category
    on no boxes: a matching of the boundary points of a rectangle as for a
    :class:`~discopy.pivotal.TemperleyLieb`, where strands may cross. The
    twist is trivial and a crossing is a swap, so over and under are
    forgotten.

    A closed loop is a scalar, which the free compact category does not
    delete: it is kept as data and never evaluated. As the category is
    symmetric, a loop is only its atomic type, whatever its orientation
    and wherever it is, so the loops are a multiset of atomic types. Two
    Brauer diagrams are equal if and only if their pairs and their loops
    are.

    A :class:`Layer` stores a Brauer diagram as plumbing, beside a
    :class:`Permutation`, and :meth:`~discopy.monoidal.Diagram.foliation`
    fuses runs of permutations, cups, caps, crossings, twists, tangles and
    matchings into one, or into a permutation when it is one.

    Parameters:
        dom : The domain, its points numbered ``0`` to ``len(dom) - 1``.
        cod : The codomain, its points numbered from ``len(dom)`` on.
        pairs : The strands, as pairs of points.
        loops : The atomic type of each loop.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> crossed = Cup(x, x.r) @ y >> Cap(x, x.r) @ y >> x @ Swap(x.r, y)
    >>> assert crossed.foliation() == Brauer(
    ...     x @ x.r @ y, x @ y @ x.r, [(0, 1), (2, 4), (3, 5)])
    >>> assert (Swap(x, y) >> Swap(y, x)).foliation() == Id(x @ y)
    >>> loop = Cap(x.r, x) >> Swap(x.r, x) >> Cup(x, x.r)
    >>> assert loop.foliation() == Brauer(Ty(), Ty(), [], [x])

    A Brauer diagram draws as a permutation, cups, caps and a permutation,
    see :meth:`to_generators`.

    >>> crossed.foliation().draw(
    ...     doctest='docs/_static/compact/brauer.svg', figsize=(3, 3))

    .. image:: /_static/compact/brauer.svg
        :align: center
    """
    planar = False

    def normal_loops(self, loops) -> tuple:
        """
        The atomic type of each loop, sorted.

        Parameters:
            loops : The type of each loop, in either orientation.

        >>> x = Ty('x')
        >>> assert Brauer(x, x, [(0, 1)]).normal_loops([x.r, x]) == (x, x)
        """
        atoms = (label.r if label.z else label for label in loops)
        return tuple(sorted(atoms, key=repr))

    def moved_loops(self, top, bottom) -> tuple:
        """
        The loops, which go nowhere as their position does not matter.

        >>> x = Ty('x')
        >>> loop = Brauer(Ty(), Ty(), [], [x])
        >>> assert loop.moved_loops(None, None) == (x, )
        """
        del top, bottom
        return self.loops

    def composite_loops(self, other, new) -> tuple:
        """
        The loops of both and the new ones, see
        :meth:`~discopy.pivotal.TemperleyLieb.composite_loops`.

        >>> x = Ty('x')
        >>> cap = Brauer(Ty(), x @ x.r, [(0, 1)])
        >>> assert cap.composite_loops(cap.dagger(), [(0, x)]) == (x, )
        """
        return self.loops + other.loops + tuple(label for _, label in new)

    @property
    def labels(self) -> tuple:
        """
        The atomic type of each loop.

        >>> x = Ty('x')
        >>> assert Brauer(Ty(), Ty(), [], [x.r]).labels == (x, )
        """
        return self.loops

    def loops_repr(self, show) -> str:
        """
        The loops as a list, with ``show`` applied to each.

        >>> Brauer(Ty(), Ty(), [], [Ty('x')]).loops_repr(str)
        '[x]'
        """
        return "[" + ", ".join(map(show, self.loops)) + "]"

    def loops_to_tree(self) -> list:
        """
        The loops as a list of trees, see :meth:`to_tree`.

        >>> loop = Brauer(Ty(), Ty(), [], [Ty('x')])
        >>> assert Brauer.loops_from_tree(loop.loops_to_tree()) == [Ty('x')]
        """
        return [label.to_tree() for label in self.loops]

    @classmethod
    def loops_from_tree(cls, tree: list) -> list:
        """
        The loops of :meth:`loops_to_tree`, see its example.

        >>> assert Brauer.loops_from_tree([]) == []
        """
        return list(map(from_tree, tree))

    @classmethod
    def from_layer(cls, layer) -> Brauer | None:
        """
        The Brauer diagram of a layer of types and plumbing, ``None`` when
        it has a generator other than a permutation, a cup, a cap, a
        crossing or a twist.

        Parameters:
            layer : The layer.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert Brauer.from_layer(Layer(x, Swap(x, y)))\\
        ...     == Brauer(x @ x @ y, x @ y @ x, [(0, 3), (1, 5), (2, 4)])
        """
        result = None
        for value in layer:
            part = cls.from_component(value)
            if part is None:
                return None
            result = part if result is None else result.juxtapose(part)
        return result

    @classmethod
    def from_component(cls, value) -> Brauer | None:
        """
        The Brauer diagram of a type or a box of plumbing, see
        :meth:`from_layer`.

        Parameters:
            value : The type or the box.
        """
        n = len(value if isinstance(value, monoidal.Ty) else value.dom)
        if isinstance(value, (monoidal.Ty, balanced.Twist)):
            dom = value if isinstance(value, monoidal.Ty) else value.dom
            return cls(dom, dom, [(i, n + i) for i in range(n)])
        if isinstance(value, symmetric.Permutation):
            return cls(value.dom, value.cod, [
                (j, n + i) for i, j in enumerate(value.perm)])
        if isinstance(value, balanced.Braid):
            return cls(value.dom, value.cod, [(0, 3), (1, 2)])
        if isinstance(value, (rigid.Cup, rigid.Cap)):
            return cls(value.dom, value.cod, [(0, 1)])
        if isinstance(value, pivotal.TemperleyLieb):
            return cls(value.dom, value.cod, value.pairs, value.labels)
        if not hasattr(value, "to_generators"):
            return None
        generators = value.to_generators()
        result = cls(generators.dom, generators.dom, [
            (i, n + i) for i in range(n)])
        for layer in generators.inside:
            this = cls.from_layer(layer)
            result = None if this is None or result is None\
                else result.compose(this)
        return result

    def to_generators(self) -> Diagram:
        """
        The Brauer diagram as a permutation bringing the two ends of each
        cup together, its cups, its caps and a permutation taking the ends
        of each cap where they go, or one permutation when it has neither.

        >>> x, y = Ty('x'), Ty('y')
        >>> brauer = Brauer(x @ x.r @ y, x @ y @ x.r, [(0, 1), (2, 4), (3, 5)])
        >>> print(brauer.to_generators())
        Cup(x, x.r) @ y @ Cap(x, x.r) >> Permutation(y @ x @ x.r, [1, 0, 2])

        A planar one is the cups and caps of a matching, see
        :meth:`~discopy.pivotal.TemperleyLieb.to_generators`.

        >>> print(Brauer(x @ x.r @ y, y, [(0, 1), (2, 3)]).to_generators())
        Cup(x, x.r) @ y
        """
        if self.loops:
            result = type(self)(self.dom, self.cod, self.pairs).to_generators()
            for label in self.loops:
                cod = result.cod
                result = result >> self.cap_factory(label, label.r) @ cod\
                    >> self.cup_factory(label, label.r) @ cod
            return result.merge_layers(fuse=False)
        if self.is_planar:
            return super().to_generators().merge_layers(fuse=False)
        n, dom, cod = len(self.dom), self.dom, self.cod
        cups = [pair for pair in self.pairs if pair[1] < n]
        caps = [(i - n, j - n) for i, j in self.pairs if i >= n]
        through = sorted(((j - n, i) for i, j in self.pairs
                          if i < n <= j))
        top = [i for pair in cups for i in pair] + [i for _, i in through]
        bottom = [j for j, _ in through] + [i for pair in caps for i in pair]
        middle = dom[:0].tensor(*(cod[j:j + 1] for j, _ in through))
        result = self.ar.from_permutation(top, dom)
        if cups:
            result = result >> self.id(dom[:0]).tensor(*(
                self.cup_factory(dom[i:i + 1], dom[j:j + 1])
                for i, j in cups)) @ middle
        if caps:
            result = result >> middle @ self.id(dom[:0]).tensor(*(
                self.cap_factory(cod[i:i + 1], cod[j:j + 1])
                for i, j in caps))
        inverse = [bottom.index(j) for j in range(len(cod))]
        result = result >> self.ar.from_permutation(inverse, result.cod)
        return result.merge_layers(fuse=False)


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
Rewrite = rewrite.Rewrite[Diagram]

Id = Diagram.id

Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.swap_factory = Swap
Diagram.functor_factory = Functor
Diagram.dual_rail_factory = DualRail
Diagram.permutation_factory = Permutation
Diagram.brauer_factory = Brauer
Layer.plumbing = (monoidal.Ty, Permutation, Brauer)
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
