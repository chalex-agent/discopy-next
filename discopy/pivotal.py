# -*- coding: utf-8 -*-

"""
The free pivotal category,
i.e. diagrams with cups and caps that can rotate by a full turn.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Nat
    Layer
    Diagram
    Box
    Cup
    Cap
    TemperleyLieb
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Equation
    Functor

Axioms
------
A pivotal category is a rigid category where left and right transpose coincide.

>>> x, y, z = map(Ty, "xyz")
>>> assert x.r == x.l and x.l.l == x == x.r.r
>>> f = Box('f', x, y)

>>> Equation(f.transpose(left=True), f.r, f.transpose(left=False)).draw(
...     doctest="docs/_static/pivotal/axiom.svg")

.. image:: /_static/pivotal/axiom.svg
    :align: center

For each diagram, we have its conjugate:

>>> d = Box('g', x @ y, z).curry()
>>> Equation(d, d.conjugate(), symbol="").draw(
...     space=2, doctest="docs/_static/pivotal/box-conjugate.svg")

.. image:: /_static/pivotal/box-conjugate.svg
    :align: center

We also have its dagger and its transpose:

>>> Equation(d.dagger(), d.rotate(), symbol="").draw(
...     space=2, doctest="docs/_static/pivotal/dagger-transpose.svg")

.. image:: /_static/pivotal/dagger-transpose.svg
    :align: center
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from copy import copy
from typing import ClassVar, Self

from discopy import cat, cmap, messages, monoidal, rigid, feedback
from discopy.abc import (
    DaggerCategory, DaggerMonoidalCategory, PivotalCategory, RigidCategory)
from discopy.feedback.closed import monoidal as planar
from discopy.cat import factory
from discopy.utils import (
    AxiomError, assert_iscomposable, classproperty, deprecated_alias,
    factory_key, factory_name, from_tree)


class Wire(feedback.Wire, rigid.Wire):
    """
    A pivotal object is a rigid object where left and right adjoints coincide,
    and a feedback object with a time step.

    Parameters:
        name : The name of the object.
        z (bool) : Whether the object is an adjoint or not.
        time_step : The number of times the object has been delayed.

    Example
    -------
    >>> from discopy import pivotal
    >>> x = Wire('x', time_step=2)
    >>> assert x.l == x.r == Wire('x', 1, time_step=2) and x.l.l == x
    >>> assert eval(repr(x.l)) == x.l and str(x.l) == 'x.r.d.d'

    The delay is strong monoidal, so it commutes with the adjoints.

    >>> y = Wire('y')
    >>> assert y.delay().r == y.r.delay() and y.delay() != y
    """
    serialised_attrs = ("name", "z", "dom", "cod", "*", "time_step")

    @property
    def l(self) -> Wire:
        """ The adjoint of the object, at the same time step. """
        result = copy(self)
        result.z, result.dom, result.cod = (self.z + 1) % 2, self.cod, self.dom
        return result

    r = l

    def __repr__(self):
        return rigid.Wire.__repr__(self)[:-1] + self.repr_time_step() + ")"
    windings = (0, 1)

    def dagger(self) -> Wire:
        """
        The dagger of a pivotal object coincides with its left and right
        adjoints, i.e. it flips the parity of the winding number ``z`` and
        swaps its domain and codomain colours.
        """
        return self.l


@factory
class Ty(rigid.Ty, planar.Ty):
    """
    A pivotal type is a rigid type with pivotal objects inside, and a
    closed feedback type that can be delayed.

    Parameters:
        inside (Wire) : The objects inside the type.
    """
    generator_factory = Wire


@factory
class Nat(rigid.Nat, Ty):
    """
    A pivotal ``Nat`` is a natural number ``n``
    seen as a pivotal type of length ``n``.

    Parameters
    ----------
    n : int
        The natural number.
    """
    l = r = property(lambda self: self)


Ty.nat_factory = Nat


class Layer(rigid.Layer, feedback.Layer):
    """ A pivotal layer is a rigid layer that can be delayed. """


@factory
# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Diagram(rigid.Diagram, planar.Diagram, PivotalCategory):
    """
    A pivotal diagram is a rigid diagram and a closed feedback diagram
    with pivotal types as domain and codomain. Its delay is the free one,
    strong monoidal so that it commutes with cups and caps. At delay zero,
    its feedback is its :class:`Trace`, a box of its own which
    :meth:`open_traces` sends to a cap, the diagram and a cup; the
    feedback of a delayed memory stays a :class:`Feedback`, which is not
    reduced through cups.

    Parameters:
        inside(Layer) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    pivotality = PivotalCategory.pivotality.failing(
        messages.NO_PLANAR_NORMAL_FORM)

    def to_drawing(self):
        return rigid.Diagram.to_drawing(
            self, functor_factory=feedback.Functor)

    @classmethod
    def dual_trace(cls, diagram: Diagram, left=False) -> Diagram:
        """
        The trace of the last wire of a diagram, the first when ``left``, as
        a cap, the diagram and a cup: the :attr:`trace_factory` of a category
        whose trace is not a box of its own, e.g.
        :class:`~discopy.tensor.Diagram`.

        Parameters:
            diagram : The diagram to trace.
            left : Whether to trace on the left or right.
        """
        wire = diagram.dom[:1] if left else diagram.dom[-1:]
        dom, cod = (diagram.dom[1:], diagram.cod[1:]) if left\
            else (diagram.dom[:-1], diagram.cod[:-1])
        if left:
            return cls.cap_factory(wire.r, wire) @ dom >> wire.r @ diagram\
                >> cls.cup_factory(wire.r, wire) @ cod
        return dom @ cls.cap_factory(wire, wire.r) >> diagram @ wire.r\
            >> cod @ cls.cup_factory(wire, wire.r)

    def open_traces(self) -> Diagram:
        """
        Send each :class:`Trace` to a cap, its argument and a cup, which is
        what :meth:`~discopy.abc.PivotalCategory.trace_duals` says it is, and
        open those inside the args of any other box, e.g. a delayed
        :class:`Feedback`, which stays a box.

        Example
        -------
        >>> x, y = Ty('x'), Ty('y')
        >>> f = Box('f', y @ x, y @ x)
        >>> assert f.trace().open_traces() == y @ Cap(x, x.r)\\
        ...     >> f @ x.r >> y @ Cup(x, x.r)
        >>> assert f.trace(left=True).open_traces()\\
        ...     == Cap(y.r, y) @ x >> y.r @ f >> Cup(y.r, y) @ x
        """
        def image(box):
            if isinstance(box, Sum):
                return self.sum_factory(
                    tuple(term.open_traces() for term in box.terms),
                    box.dom, box.cod)
            if box.args and not isinstance(box, Trace):
                return box.rebuild(
                    args=tuple(arg.open_traces() for arg in box.args))
            if not isinstance(box, Trace):
                return box
            result = box.arg.open_traces()
            for _ in box.mem.inside:
                result = self.dual_trace(result, box.left)
            return result
        result = self.id(self.dom)
        for layer in self.inside:
            for box, offset in layer.boxes_and_offsets:
                cod = result.cod
                result >>= cod[:offset] @ image(box)\
                    @ cod[offset + len(box.dom):]
        return result

    trace_duals = PivotalCategory.trace_duals.modulo(open_traces)
    trace_superposing_left = PivotalCategory.trace_superposing_left.modulo(
        open_traces)
    trace_superposing_right = PivotalCategory.trace_superposing_right\
        .modulo(open_traces)

    sum_factory: ClassVar[type["Sum"]]
    box_factory: ClassVar[type["Box"]]
    functor_factory: ClassVar[type["Functor"]]
    plumbing_factory = classproperty(
        lambda cls: cls.temperley_lieb_factory)
    cup_factory: ClassVar[type["Cup"]]
    cap_factory: ClassVar[type["Cap"]]
    ob = Ty
    layer_factory = Layer

    def dagger(self):
        """
        The dagger of a pivotal diagram is its vertical reflection.

        Example
        -------
        >>> x, y, z = map(Ty, "xyz")
        >>> f = Box('f', x @ y, z).curry()

        >>> Equation(f, f.dagger(), symbol="$\\\\mapsto$").draw(
        ...     asymmetry=.1,
        ...     doctest="docs/_static/pivotal/dagger.svg")

        .. image:: /_static/pivotal/dagger.svg
            :align: center
        """
        return cat.Arrow.dagger(self)

    def conjugate(self):
        """
        The horizontal reflection of a diagram,
        defined as the dagger of the rotation.

        Equivalently, it is the rotation of the dagger.

        Example
        -------
        >>> x, y, z = map(Ty, "xyz")
        >>> x, y, z = map(Ty, "xyz")
        >>> f = Box('f', x @ y, z).curry()
        >>> assert f.conjugate() == f[::-1].rotate() == f.rotate()[::-1]

        >>> Equation(f, f.conjugate(), symbol="$\\\\mapsto$").draw(
        ...     doctest="docs/_static/pivotal/conjugate.svg")

        .. image:: /_static/pivotal/conjugate.svg
            :align: center
        """
        return self.rotate().dagger()

    dagger_involution = DaggerCategory.dagger_involution
    dagger_involution_rigid = DaggerCategory.dagger_involution.weaken(
        within=RigidCategory)
    dagger_contravariance = DaggerCategory.dagger_contravariance
    dagger_contravariance_rigid = DaggerCategory.dagger_contravariance\
        .weaken(within=RigidCategory)
    dagger_monoidality = DaggerMonoidalCategory.dagger_monoidality.failing(
        messages.NO_PLANAR_NORMAL_FORM)
    rotate_contravariance = PivotalCategory.rotate_contravariance.failing(
        messages.FEEDBACK_HAS_NO_ROTATION)
    rotate_contravariance_rigid = PivotalCategory.rotate_contravariance\
        .weaken(within=RigidCategory)
    adjunction = PivotalCategory.adjunction.failing(
        messages.FEEDBACK_HAS_NO_ROTATION)
    adjunction_rigid = PivotalCategory.adjunction.weaken(within=RigidCategory)
    dagger_involution_monoidal = None
    dagger_contravariance_monoidal = None
    dagger_monoidality_monoidal = None


# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Box(rigid.Box, planar.Box, Diagram):
    """
    A pivotal box is a rigid box in a pivotal diagram.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
        time_step (int) : The number of times the box has been delayed.
    """
    serialised_attrs = rigid.Box.serialised_attrs + ("time_step", )

    def __init__(self, name, dom, cod, *args, time_step: int = 0, **params):
        rigid.Box.__init__(self, name, dom, cod, *args, **params)
        self._time_step = time_step

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        time_step = f", time_step={self.time_step}" if self.time_step else ""
        return rigid.Box.__repr__(self)[:-1] + time_step + ")"

    def __str__(self):
        if self.args and not self.z:
            return feedback.Box.__str__(self)
        return rigid.Box.__str__(self) + feedback.str_delayed(self.time_step)

    def rotate(self, left=False):
        del left
        return self.rebuild(
            dom=self.cod.r, cod=self.dom.r, z=(self.z + 1) % 2)

    @property
    def is_conjugate(self):
        """ Whether the box is a conjugate, i.e. the transpose of a dagger. """
        return self.is_dagger and bool(self.z)

    def to_drawing(self):
        result = super().to_drawing()
        if not self.args:
            result.is_conjugate = self.is_conjugate
        return result


# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Cup(rigid.Cup, Box):
    """
    A pivotal cup is a rigid cup of pivotal types.

    Parameters:
        left (Ty) : The atomic type.
        right (Ty) : Its adjoint.
    """

    def dagger(self) -> Cap:
        """ The dagger of a pivotal cup. """
        return self.cap_factory(self.left, self.right)


# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Cap(rigid.Cap, Box):
    """
    A pivotal cap is a rigid cap of pivotal types.

    Parameters:
        left (Ty) : The atomic type.
        right (Ty) : Its adjoint.
    """

    def dagger(self) -> Cup:
        """ The dagger of a pivotal cap. """
        return self.cup_factory(self.left, self.right)


class TemperleyLieb(Box):
    """
    A morphism of the free pivotal category on no boxes, i.e. a planar
    matching of the boundary points of a rectangle: every point of the
    domain and the codomain is joined to exactly one other, and no two
    strands cross. A strand joins a wire of the domain to the same wire
    of the codomain, or two wires on one side that are adjoint, as a
    :class:`Cup` or a :class:`Cap` does.

    A closed loop is a scalar, which the free pivotal category does not
    delete: it is kept as data and never evaluated. A loop floats in a
    region of the strip, i.e. a face of the matching, and may hold loops
    of its own, so the loops of a region are a multiset of rooted trees.
    A loop is labelled by its type at its leftmost point read downwards,
    e.g. ``x`` for ``Cap(x, x.r) >> Cup(x, x.r)`` and ``x.r`` for the same
    loop the other way round, which differ as the category is pivotal and
    not spherical. Each forest is in a canonical form, that of Aho,
    Hopcroft and Ullman, so two matchings are equal if and only if their
    pairs and their loops are, see :attr:`loops`.

    A :class:`Layer` stores a matching as plumbing, and the identity
    matching is the identity diagram.

    Parameters:
        dom : The domain, its points numbered ``0`` to ``len(dom) - 1``.
        cod : The codomain, its points numbered from ``len(dom)`` on.
        pairs : The strands, as pairs of points.
        loops : The loops, as pairs of a region and a forest, see
            :attr:`loops`.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> snake = x @ Cap(x.r, x) >> Cup(x, x.r) @ x
    >>> assert snake.foliation() == Id(x)
    >>> loop = Cap(x, x.r) >> Cup(x, x.r)
    >>> assert loop.foliation() == TemperleyLieb(
    ...     Ty(), Ty(), [], [(0, [(x, [])])])
    >>> cups = Cup(x, x.r) @ y >> y @ Cap(x, x.r)
    >>> assert cups.foliation() == TemperleyLieb(
    ...     x @ x.r @ y, y @ x @ x.r, [(0, 1), (2, 3), (4, 5)])

    A matching draws as its cups and caps, see :meth:`to_generators`, into
    which :meth:`~discopy.monoidal.Diagram.foliation` fuses runs of them.

    >>> cups.foliation().draw(
    ...     doctest='docs/_static/pivotal/temperley-lieb.svg', figsize=(3, 2))

    .. image:: /_static/pivotal/temperley-lieb.svg
        :align: center
    """
    serialised_attrs = ("dom", "cod", "pairs", "loops")
    planar = True

    def __init__(self, dom: Ty, cod: Ty, pairs: Iterable[Sequence[int]],
                 loops: Iterable = ()):
        n, m = len(dom), len(cod)
        self.pairs = tuple(sorted(tuple(sorted(pair)) for pair in pairs))
        points = sorted(i for pair in self.pairs for i in pair)
        if points != list(range(n + m)):
            raise ValueError(messages.NOT_A_MATCHING.format(n, m, self.pairs))
        wire = lambda i: dom[i:i + 1] if i < n else cod[i - n:i - n + 1]
        for i, j in self.pairs:
            if (i < n) != (j < n) and wire(i) != wire(j):
                raise AxiomError(messages.NOT_COMPOSABLE.format(
                    wire(i), wire(j), wire(i), wire(j)))
            if (i < n) == (j < n):
                wire(i).assert_isadjoint(wire(j))
        name = f"{type(self).__name__}({list(map(list, self.pairs))})"
        self.dom, self.cod = dom, cod
        if self.planar and not self.is_planar:
            raise ValueError(messages.NOT_PLANAR.format(self.pairs))
        self.loops = self.normal_loops(loops)
        super().__init__(name, dom, cod, draw_as_wires=True)

    @property
    def faces(self) -> tuple[int, ...]:
        """
        The region of each interval of the boundary, as the least interval
        in it: the interval left of the ``i``-th point of the domain is
        ``i``, the one right of the last is ``len(dom)``, and those of the
        codomain follow, from ``len(dom) + 1``. The two sides of the strip
        join the first and the last intervals of each.

        >>> x = Ty('x')
        >>> assert TemperleyLieb(x, x, [(0, 1)]).faces == (0, 1, 0, 1)
        >>> assert TemperleyLieb(x @ x.r, Ty(), [(0, 1)]).faces == (0, 1, 0, 0)
        """
        n, m = len(self.dom), len(self.cod)
        root = list(range(n + m + 2))

        def find(i):
            while root[i] != i:
                i = root[i]
            return i

        def union(i, j):
            i, j = find(i), find(j)
            root[max(i, j)] = min(i, j)
        union(0, n + 1)
        union(n, n + m + 1)
        left = lambda point: point + (point >= n)
        for i, j in self.pairs:
            turns = (i < n) == (j < n)
            union(left(i), left(j) + turns)
            union(left(i) + 1, left(j) + 1 - turns)
        return tuple(map(find, range(n + m + 2)))

    @staticmethod
    def normal_tree(tree) -> tuple:
        """
        The canonical form of a tree of loops, its children sorted by their
        own canonical form, as Aho, Hopcroft and Ullman encode a rooted
        tree up to isomorphism.

        Parameters:
            tree : A pair of the label of a loop and a forest of loops.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert TemperleyLieb.normal_tree((x, [(y, []), (x, [])]))\\
        ...     == (x, ((x, ()), (y, ())))
        """
        label, children = tree
        return label, TemperleyLieb.normal_forest(children)

    @staticmethod
    def normal_forest(forest) -> tuple:
        """
        The canonical form of a forest of loops, see :meth:`normal_tree`.

        Parameters:
            forest : An iterable of trees of loops.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert TemperleyLieb.normal_forest([(y, []), (x, [])])\\
        ...     == ((x, ()), (y, ()))
        """
        key = lambda tree: (repr(tree[0]), tuple(map(key, tree[1])))
        return tuple(sorted(map(TemperleyLieb.normal_tree, forest), key=key))

    def normal_loops(self, loops: Iterable) -> tuple:
        """
        The loops in their canonical form: each region named by the least
        interval in it, see :attr:`faces`, with one forest in canonical form,
        see :meth:`normal_forest`.

        Parameters:
            loops : Pairs of an interval of the boundary and a forest.

        >>> x, y = Ty('x'), Ty('y')
        >>> line = TemperleyLieb(x, x, [(0, 1)])
        >>> assert line.normal_loops([(2, [(y, [])])]) == ((0, ((y, ()), )), )
        """
        result, faces = {}, self.faces
        for interval, forest in loops:
            face = faces[interval]
            result[face] = result.get(face, ()) + tuple(forest)
        return tuple((face, self.normal_forest(forest))
                     for face, forest in sorted(result.items()) if forest)

    @property
    def labels(self) -> tuple:
        """
        The label of each loop, at any depth.

        >>> x, y = Ty('x'), Ty('y')
        >>> nested = TemperleyLieb(Ty(), Ty(), [], [(0, [(x, [(y, [])])])])
        >>> assert nested.labels == (x, y)
        """
        def flat(forest):
            return tuple(label for tree in forest
                         for label in (tree[0], ) + flat(tree[1]))
        return tuple(label for _, forest in self.loops
                     for label in flat(forest))

    def moved_loops(self, top, bottom) -> tuple:
        """
        The loops of the matching with the intervals of its domain sent by
        ``top`` and those of its codomain by ``bottom``, used to tensor,
        transpose and take the dagger.

        Parameters:
            top : The new interval of each interval of the domain.
            bottom : The new interval of each interval of the codomain.

        >>> x = Ty('x')
        >>> loop = TemperleyLieb(Ty(), Ty(), [], [(0, [(x, [])])])
        >>> assert loop.moved_loops(lambda i: i + 1, None)\\
        ...     == ((1, ((x, ()), )), )
        """
        n = len(self.dom)
        return tuple((top(face) if face <= n else bottom(face - n - 1),
                      forest) for face, forest in self.loops)

    def composite_loops(
            self, other: TemperleyLieb, new: list[tuple[int, Ty]]) -> tuple:
        """
        The loops of the composite of ``self`` then ``other``, given the
        loops ``new`` that close through the middle, each as the position of
        its leftmost point in the middle and its label. A region of the
        composite is a union of faces of the two, joined along the middle,
        and the region just right of the leftmost point of a new loop is the
        one it holds.

        Parameters:
            other : The matching below.
            new : The new loops.

        >>> x = Ty('x')
        >>> cap = TemperleyLieb(Ty(), x @ x.r, [(0, 1)])
        >>> assert cap.composite_loops(cap.dagger(), [(0, x)])\\
        ...     == ((0, [(x, [])]), )
        """
        n, m = len(self.dom), len(self.cod)
        offset = n + m + 2
        root = list(range(offset + m + len(other.cod) + 2))

        def find(i):
            while root[i] != i:
                i = root[i]
            return i

        def union(i, j):
            i, j = find(i), find(j)
            root[max(i, j)] = min(i, j)
        for i, face in enumerate(self.faces):
            union(i, face)
        for i, face in enumerate(other.faces):
            union(offset + i, offset + face)
        for j in range(m + 1):
            union(n + 1 + j, offset + j)
        content: dict[int, list] = {}
        for face, forest in self.loops:
            content.setdefault(find(face), []).extend(forest)
        for face, forest in other.loops:
            content.setdefault(find(offset + face), []).extend(forest)
        held: dict[int, list] = {}
        for j, label in new:
            held.setdefault(find(n + 1 + j), []).append(
                (label, find(n + 2 + j)))

        def forest(region):
            return content.get(region, []) + [
                (label, forest(inside)) for label, inside in held.get(
                    region, [])]
        boundary = list(range(n + 1)) + [
            offset + m + 1 + j for j in range(len(other.cod) + 1)]
        regions = dict.fromkeys(map(find, boundary))
        return tuple((boundary.index(next(
            i for i in boundary if find(i) == region)), forest(region))
            for region in regions)

    @property
    def is_planar(self) -> bool:
        """
        Whether no two strands cross, going round the boundary.

        >>> x = Ty('x')
        >>> assert TemperleyLieb(x, x, [(0, 1)]).is_planar
        """
        n, m = len(self.dom), len(self.cod)
        position = lambda i: i if i < n else 2 * n + m - 1 - i
        chords = [sorted(map(position, pair)) for pair in self.pairs]
        return not any(a < c < b < d for a, b in chords for c, d in chords)

    @property
    def is_identity(self) -> bool:
        """
        Whether the matching is the identity.

        >>> x = Ty('x')
        >>> assert TemperleyLieb(x, x, [(0, 1)]).is_identity
        """
        n = len(self.dom)
        return len(self.cod) == n and not self.loops\
            and self.pairs == tuple((i, n + i) for i in range(n))

    def setoid(self):
        if self.is_identity:
            return (), self.dom, self.cod
        return (factory_key(type(self)), self.dom, self.cod, self.pairs,
                self.loops)

    def __getnewargs__(self):
        return self.dom, self.cod, list(self.pairs), self.loops

    def __repr__(self):
        loops = f", {self.loops_repr(repr)}" if self.loops else ""
        return f"{factory_name(type(self))}({self.dom!r}, {self.cod!r}, "\
            f"{list(map(list, self.pairs))}{loops})"

    def __str__(self):
        loops = f", {self.loops_repr(str)}" if self.loops else ""
        return f"{type(self).__name__}({self.dom}, {self.cod}, "\
            f"{list(map(list, self.pairs))}{loops})"

    def loops_repr(self, show) -> str:
        """
        The loops as nested lists, with ``show`` applied to each label.

        Parameters:
            show : ``repr`` or ``str``.

        >>> loop = TemperleyLieb(Ty(), Ty(), [], [(0, [(Ty('x'), [])])])
        >>> loop.loops_repr(str)
        '[(0, [(x, [])])]'
        """
        def forest(trees):
            return "[" + ", ".join(
                f"({show(label)}, {forest(children)})"
                for label, children in trees) + "]"
        return "[" + ", ".join(
            f"({face}, {forest(trees)})" for face, trees in self.loops) + "]"

    @classmethod
    def from_layer(cls, layer) -> TemperleyLieb | None:
        """
        The matching of a layer of types, cups, caps and matchings, ``None``
        when it has any other box.

        Parameters:
            layer : The layer.

        >>> x = Ty('x')
        >>> assert TemperleyLieb.from_layer(Layer(x, Cup(x.r, x)))\\
        ...     == TemperleyLieb(x @ x.r @ x, x, [(0, 3), (1, 2)])
        """
        parts = []
        for value in layer:
            if isinstance(value, rigid.Ty):
                parts.append(cls(value, value, [
                    (i, len(value) + i) for i in range(len(value))]))
            elif isinstance(value, (rigid.Cup, rigid.Cap)):
                parts.append(cls(value.dom, value.cod, [(0, 1)]))
            elif isinstance(value, TemperleyLieb):
                parts.append(value)
            else:
                return None
        result = parts[0]
        for part in parts[1:]:
            result = result.juxtapose(part)
        return result

    def juxtapose(self, other: TemperleyLieb) -> Self:
        """
        The matching of the two side by side, ``self`` on the left.

        Parameters:
            other : The matching on the right.
        """
        n, m, p = len(self.dom), len(self.cod), len(other.dom)
        index = lambda i: i if i < n else i + p
        shift = lambda i: i + n if i < p else i + n + m
        bottom = n + p + 1
        return type(self)(self.dom @ other.dom, self.cod @ other.cod, [
            tuple(map(index, pair)) for pair in self.pairs] + [
            tuple(map(shift, pair)) for pair in other.pairs],
            self.moved_loops(lambda i: i, lambda j: bottom + j)
            + other.moved_loops(lambda i: n + i, lambda j: bottom + m + j))

    def compose(self, other: TemperleyLieb) -> Self:
        """
        The matching of ``self`` then ``other``, following each strand
        through the middle, with the loops it closes there, see
        :meth:`composite_loops`.

        Parameters:
            other : The matching below.

        >>> x = Ty('x')
        >>> cap, cup = TemperleyLieb(Ty(), x @ x.r, [(0, 1)]),\\
        ...     TemperleyLieb(x @ x.r, Ty(), [(0, 1)])
        >>> assert cap.compose(cup).loops == ((0, ((x, ()), )), )
        """
        assert_iscomposable(self, other)
        n, m, k = len(self.dom), len(self.cod), len(other.cod)
        link = {}
        for i, j in self.pairs:
            a, b = [('a', i) if i < n else ('m', i - n) for i in (i, j)]
            link.setdefault(a, []).append(b)
            link.setdefault(b, []).append(a)
        for i, j in other.pairs:
            a, b = [('m', i) if i < m else ('c', i - m) for i in (i, j)]
            link.setdefault(a, []).append(b)
            link.setdefault(b, []).append(a)
        seen, pairs = set(), []
        for start in [('a', i) for i in range(n)] + [
                ('c', i) for i in range(k)]:
            if start in seen:
                continue
            previous, point = None, start
            seen.add(start)
            while True:
                after = [x for x in link[point] if x != previous]\
                    or link[point]
                previous, point = point, after[0]
                seen.add(point)
                if point[0] != 'm':
                    break
            pairs.append(tuple(
                i if side == 'a' else n + i for side, i in (start, point)))
        new = []
        for j in range(m):
            if ('m', j) in seen:
                continue
            previous, point = None, ('m', j)
            while point not in seen:
                seen.add(point)
                after = [x for x in link[point] if x != previous]\
                    or link[point]
                previous, point = point, after[0]
            new.append((j, self.cod[j:j + 1]))
        return type(self)(self.dom, other.cod, pairs,
                          self.composite_loops(other, new))

    def fuse(self, other: TemperleyLieb) -> Diagram:
        """
        The composite with another matching as one matching, i.e. the
        identity when it is one.

        Parameters:
            other : The matching to compose with.

        >>> x = Ty('x')
        >>> cap = TemperleyLieb(Ty(), x @ x.r, [(0, 1)])
        >>> assert cap.fuse(cap[::-1]).loops
        """
        result = self.compose(other)
        return self.id(self.dom) if result.is_identity else result

    def to_generators(self) -> Diagram:
        """
        The matching as cups below caps: the strands of the domain are
        removed innermost first by cups, then those of the codomain are
        added outermost first by caps.

        >>> x = Ty('x')
        >>> matching = TemperleyLieb(x @ x.r @ x, x, [(0, 3), (1, 2)])
        >>> assert matching.to_generators() == x @ Cup(x.r, x)
        """
        def grow(result, at, forest):
            for label, children in forest:
                cod = result.cod
                result = result >> cod[:at] @ self.cap_factory(
                    label, label.r) @ cod[at:]
                result = grow(result, at + 1, children)
                result = result >> cod[:at] @ self.cup_factory(
                    label, label.r) @ cod[at:]
            return result

        def innermost(points, matched):
            removed = []
            while True:
                pair = next((i for i in range(len(points) - 1) if (
                    points[i], points[i + 1]) in matched), None)
                if pair is None:
                    return removed
                removed.append(pair)
                del points[pair:pair + 2]
        n = len(self.dom)
        matched = set(self.pairs)
        result = self.id(self.dom)
        for face, forest in self.loops:
            if face <= n:
                result = grow(result, face, forest)
        for i in innermost(list(range(n)), matched):
            cod = result.cod
            result = result >> cod[:i] @ self.cup_factory(
                cod[i:i + 1], cod[i + 1:i + 2]) @ cod[i + 2:]
        typ, steps = self.cod, []
        for i in innermost(list(range(n, n + len(self.cod))), matched):
            steps.append((i, typ[i:i + 1], typ[i + 1:i + 2]))
            typ = typ[:i] @ typ[i + 2:]
        for i, left, right in steps[::-1]:
            cod = result.cod
            result = result >> cod[:i] @ self.cap_factory(left, right)\
                @ cod[i:]
        for face, forest in self.loops:
            if face > n:
                result = grow(result, face - n - 1, forest)
        return result

    def to_drawing(self):
        """ Draw as the cups and caps of :meth:`to_generators`. """
        return self.to_generators().to_drawing()

    def to_tree(self) -> dict:
        """
        Serialise a matching, see :func:`~discopy.utils.dumps`.

        >>> from discopy.utils import dumps, loads
        >>> x = Ty('x')
        >>> matching = TemperleyLieb(x @ x.r @ x, x, [(0, 3), (1, 2)])
        >>> assert loads(dumps(matching)) == matching
        """
        result = dict(
            factory=factory_name(type(self)), dom=self.dom.to_tree(),
            cod=self.cod.to_tree(), pairs=list(map(list, self.pairs)))
        if self.loops:
            result['loops'] = self.loops_to_tree()
        return result

    def loops_to_tree(self) -> list:
        """
        The loops as nested lists, see :meth:`to_tree`.

        >>> loop = TemperleyLieb(Ty(), Ty(), [], [(0, [(Ty('x'), [])])])
        >>> assert TemperleyLieb.loops_from_tree(loop.loops_to_tree())\\
        ...     == [(0, [(Ty('x'), [])])]
        """
        forest = lambda trees: [
            [label.to_tree(), forest(children)] for label, children in trees]
        return [[face, forest(trees)] for face, trees in self.loops]

    @classmethod
    def loops_from_tree(cls, tree: list) -> list:
        """
        The loops of :meth:`loops_to_tree`, see its example.

        Parameters:
            tree : The loops as nested lists.

        >>> assert TemperleyLieb.loops_from_tree([]) == []
        """
        forest = lambda trees: [
            (from_tree(label), forest(children)) for label, children in trees]
        return [(face, forest(trees)) for face, trees in tree]

    @classmethod
    def from_tree(cls, tree: dict) -> TemperleyLieb:
        dom, cod = map(from_tree, (tree['dom'], tree['cod']))
        return cls(dom, cod, tree['pairs'],
                   cls.loops_from_tree(tree.get('loops', [])))

    def dagger(self) -> TemperleyLieb:
        n, m = len(self.dom), len(self.cod)
        index = lambda i: m + i if i < n else i - n
        return type(self)(self.cod, self.dom, [
            tuple(map(index, pair)) for pair in self.pairs],
            self.moved_loops(lambda i: m + 1 + i, lambda j: j))

    def rotate(self, left=False):
        n, m = len(self.dom), len(self.cod)
        index = lambda i: m + n - 1 - i if i < n else m - 1 - (i - n)
        dom, cod = (x.l if left else x.r for x in (self.cod, self.dom))
        return type(self)(dom, cod, [
            tuple(map(index, pair)) for pair in self.pairs],
            self.moved_loops(lambda i: m + 1 + n - i, lambda j: m - j))

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))

    def tensor(self, *others):
        """
        Tensoring a matching with matchings and types gives one wider
        matching. A generator interrupts the run, from which point the
        layers are those of an ordinary :meth:`.monoidal.Diagram.tensor`.

        >>> x = Ty('x')
        >>> cup = TemperleyLieb(x @ x.r, Ty(), [(0, 1)])
        >>> assert cup.tensor(x)\\
        ...     == TemperleyLieb(x @ x.r @ x, x, [(0, 1), (2, 3)])
        """
        result, i = self, 0
        while i < len(others) and (
                type(others[i]) is type(self)
                or isinstance(others[i], rigid.Ty)
                or isinstance(others[i], Diagram) and not others[i].inside):
            other, i = others[i], i + 1
            other = other.dom if isinstance(other, Diagram)\
                and not isinstance(other, type(self)) else other
            result = result.juxtapose(other if isinstance(
                other, type(self)) else type(self)(
                    other, other, [(j, len(other) + j)
                                   for j in range(len(other))]))
        rest = others[i:]
        return result if not rest\
            else super(TemperleyLieb, result).tensor(*rest)

    def __rmatmul__(self, other):
        if not isinstance(other, rigid.Ty):
            return super().__rmatmul__(other)
        return type(self)(other, other, [
            (j, len(other) + j) for j in range(len(other))]).juxtapose(self)


# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Sum(rigid.Sum, planar.Sum, Box):
    """
    A pivotal sum is a sum of pivotal diagrams.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.
    """


class Functor(rigid.Functor, planar.Functor):
    """
    A pivotal functor is a rigid functor on a pivotal category. It sends a
    :class:`TemperleyLieb` to the image of its cups and caps, fused into
    one matching again in a free pivotal codomain.

    Parameters:
        ob_map (Mapping[Ty, Ty]) :
            Map from atomic :class:`Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain of the functor.

    >>> x = Ty('x')
    >>> matching = TemperleyLieb(x @ x.r, x @ x.r, [(0, 1), (2, 3)])
    >>> assert Functor.id(Diagram)(matching) == matching
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, TemperleyLieb):
            result = self(other.to_generators())
            return result.merge_layers()\
                if isinstance(result, monoidal.Diagram) else result
        return super().__call__(other)


Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.functor_factory = Functor
Diagram.cup_factory, Diagram.cap_factory = Cup, Cap
Diagram.temperley_lieb_factory = TemperleyLieb
Layer.plumbing = (rigid.Ty, TemperleyLieb)
Diagram.sum_factory = Sum
CMap = cmap.CMap[Diagram]
Id = Diagram.id


class Equation(rigid.Equation):
    """ The :class:`rigid.Equation` of pivotal diagrams. """


__getattr__ = deprecated_alias(__name__, {"Ob": "Wire", "PRO": "Nat"})


Bubble = Box.from_args
