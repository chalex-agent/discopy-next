# -*- coding: utf-8 -*-

"""
The free compact category, i.e. diagrams with swaps, cups and caps.

A compact diagram is a symmetric closed diagram, see
:mod:`~discopy.closed.symmetric`, with internal hom ``x ⊸ y = x* @ y``: its
evaluation and currying are the cups and caps of :mod:`~discopy.rigid`.

>>> from discopy import closed
>>> X, Y, Z = map(Ty, "XYZ")
>>> f = Box("f", X @ Y, Z)
>>> assert isinstance(f, closed.symmetric.Diagram)
>>> assert f.curry() == X @ Cap(Y, Y.l) >> f @ Y.l
>>> assert Diagram.ev(Z, Y) == Z @ Cup(Y.l, Y)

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

>>> X, Y = map(Ty, "XY")

Snake equations
===============

>>> snake = Equation(Id(X.l).transpose(left=True), Id(X), Id(X.r).transpose())
>>> assert snake
>>> snake.draw(doctest="docs/_static/compact/snake.svg")

.. image:: /_static/compact/snake.svg
    :align: center

Yanking
=======
a.k.a. Reidemeister move 1

>>> cap_yanking = Equation(Cap(X, X.r) >> Swap(X, X.r), Cap(X.r, X))
>>> cup_yanking = Equation(Swap(X, X.r) >> Cup(X.r, X), Cup(X, X.r))
>>> assert cap_yanking and cup_yanking
>>> Equation(cap_yanking, cup_yanking, symbol="", space=1).draw(
...     doctest="docs/_static/compact/yanking_cup_and_cap.svg")

.. image:: /_static/compact/yanking_cup_and_cap.svg
    :align: center

Coherence
=========

>>> assert Equation(Diagram.caps(X @ Y, Y.r @ X.r),
...     Cap(X, X.r) @ Cap(Y, Y.r) >> X @ Diagram.swap(X.r, Y @ Y.r))
"""

from __future__ import annotations

from typing import ClassVar

# pylint: disable=inconsistent-mro  # astroid misreads the MRO, C3 does not

from discopy import (
    balanced, symmetric, ribbon, pivotal, feedback, cmap, hypergraph,
    messages, monoidal, rigid)
from discopy.abc import (
    BalancedTracedCategory, CommutativeResiduatedMonoid, CompactCategory,
    TracedCategory)
from discopy.cat import category
from discopy.feedback.closed import symmetric as traced
from discopy.utils import export, classproperty, deprecated_alias, from_tree


@category
class Ty(ribbon.Ty, traced.Ty):  # ty: ignore[inconsistent-mro]
    """
    A compact type is a pivotal type and a symmetric closed feedback type,
    as a compact diagram is a pivotal diagram and a traced one.

    >>> from discopy import closed
    >>> X = Ty("X")
    >>> assert isinstance(X, closed.symmetric.Ty)
    >>> assert isinstance(Diagram.id(X), closed.symmetric.Diagram)

    Its terms are those of a biclosed type, applied to a name or a function.
    """
    __call__ = pivotal.Ty.__call__
    exponential_symmetry = CommutativeResiduatedMonoid.exponential_symmetry\
        .failing(messages.PREGROUP_EXPONENTIALS)


@Ty.extend
class Nat:
    """
    A natural number as a compact type is self-dual and its tensor is the
    sum, so its two exponentials coincide, unlike those of a compact type.

    >>> x, y = Ty.Nat(1), Ty.Nat(2)
    >>> assert x << y == y >> x == Ty.Nat(3)
    """
    exponential_symmetry = CommutativeResiduatedMonoid.exponential_symmetry


class Layer(feedback.symmetric.Layer, pivotal.Layer):
    """ A compact layer with permutation plumbing and rigid rotation. """


@category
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
    Brauer: ClassVar[type["Brauer"]]
    Plumbing = classproperty(lambda cls: cls.Brauer)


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


@Diagram.factory
class Brauer(Diagram.TemperleyLieb):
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
    >>> X, Y = map(Ty, "XY")
    >>> crossed = Cup(X, X.r) @ Y >> Cap(X, X.r) @ Y >> X @ Swap(X.r, Y)
    >>> assert crossed.foliation() == Brauer(
    ...     X @ X.r @ Y, X @ Y @ X.r, [(0, 1), (2, 4), (3, 5)])
    >>> assert (Swap(X, Y) >> Swap(Y, X)).foliation() == Id(X @ Y)
    >>> loop = Cap(X.r, X) >> Swap(X.r, X) >> Cup(X, X.r)
    >>> assert loop.foliation() == Brauer(Ty(), Ty(), [], [X])

    A Brauer diagram draws as a permutation, cups, caps and a permutation,
    see :meth:`to_generators`.

    >>> crossed.foliation().draw(
    ...     doctest="docs/_static/compact/brauer.svg", figsize=(3, 3))

    .. image:: /_static/compact/brauer.svg
        :align: center
    """
    planar = False

    def normal_loops(self, loops) -> tuple:
        """
        The atomic type of each loop, sorted.

        Parameters:
            loops : The type of each loop, in either orientation.

        >>> X = Ty("X")
        >>> assert Brauer(X, X, [(0, 1)]).normal_loops([X.r, X]) == (X, X)
        """
        atoms = (label.r if label.z else label for label in loops)
        return tuple(sorted(atoms, key=repr))

    def moved_loops(self, top, bottom) -> tuple:
        """
        The loops, which go nowhere as their position does not matter.

        >>> X = Ty("X")
        >>> loop = Brauer(Ty(), Ty(), [], [X])
        >>> assert loop.moved_loops(None, None) == (X, )
        """
        del top, bottom
        return self.loops

    def composite_loops(self, other, new) -> tuple:
        """
        The loops of both and the new ones, see
        :meth:`~discopy.pivotal.TemperleyLieb.composite_loops`.

        >>> X = Ty("X")
        >>> cap = Brauer(Ty(), X @ X.r, [(0, 1)])
        >>> assert cap.composite_loops(cap.dagger(), [(0, X)]) == (X, )
        """
        return self.loops + other.loops + tuple(label for _, label in new)

    @property
    def labels(self) -> tuple:
        """
        The atomic type of each loop.

        >>> X = Ty("X")
        >>> assert Brauer(Ty(), Ty(), [], [X.r]).labels == (X, )
        """
        return self.loops

    def loops_repr(self, show) -> str:
        """
        The loops as a list, with ``show`` applied to each.

        >>> Brauer(Ty(), Ty(), [], [Ty("X")]).loops_repr(str)
        '[X]'
        """
        return "[" + ", ".join(map(show, self.loops)) + "]"

    def loops_to_tree(self) -> list:
        """
        The loops as a list of trees, see :meth:`to_tree`.

        >>> loop = Brauer(Ty(), Ty(), [], [Ty("X")])
        >>> assert Brauer.loops_from_tree(loop.loops_to_tree()) == [Ty("X")]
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

        >>> X, Y = map(Ty, "XY")
        >>> assert Brauer.from_layer(Layer(X, Swap(X, Y)))\\
        ...     == Brauer(X @ X @ Y, X @ Y @ X, [(0, 3), (1, 5), (2, 4)])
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

        >>> X, Y = map(Ty, "XY")
        >>> brauer = Brauer(X @ X.r @ Y, X @ Y @ X.r, [(0, 1), (2, 4), (3, 5)])
        >>> print(brauer.to_generators())
        Cup(X, X.r) @ Y @ Cap(X, X.r) >> Permutation(Y @ X @ X.r, [1, 0, 2])

        A planar one is the cups and caps of a matching, see
        :meth:`~discopy.pivotal.TemperleyLieb.to_generators`.

        >>> print(Brauer(X @ X.r @ Y, Y, [(0, 1), (2, 3)]).to_generators())
        Cup(X, X.r) @ Y
        """
        if self.loops:
            result = type(self)(self.dom, self.cod, self.pairs).to_generators()
            for label in self.loops:
                cod = result.cod
                result = result >> self.Cap(label, label.r) @ cod\
                    >> self.Cup(label, label.r) @ cod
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
                self.Cup(dom[i:i + 1], dom[j:j + 1])
                for i, j in cups)) @ middle
        if caps:
            result = result >> middle @ self.id(dom[:0]).tensor(*(
                self.Cap(cod[i:i + 1], cod[j:j + 1])
                for i, j in caps))
        inverse = [bottom.index(j) for j in range(len(cod))]
        result = result >> self.ar.from_permutation(inverse, result.cod)
        return result.merge_layers(fuse=False)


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
    requires = CompactCategory

    def __call__(self, other):
        if isinstance(other, (symmetric.Swap, symmetric.Permutation)):
            return symmetric.Functor.__call__(self, other)
        return ribbon.Functor.__call__(self, other)


CMap = cmap.CMap[Diagram]

Id = Diagram.id

Layer.plumbing = (monoidal.Ty, Permutation, Brauer)
Hypergraph = hypergraph.Hypergraph[Diagram]
Diagram.yanking = BalancedTracedCategory.yanking.modulo(Diagram.to_hypergraph)


class Equation(symmetric.Equation):
    """ The :class:`symmetric.Equation` of compact diagrams. """
    up_to = staticmethod(Diagram.to_hypergraph)


__getattr__ = deprecated_alias(__name__, {"Ob": "Wire"})


Bubble = Diagram.Box.from_args

export(__name__)
