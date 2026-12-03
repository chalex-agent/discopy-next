# -*- coding: utf-8 -*-

"""
The free ribbon category, i.e. diagrams with braids, cups and caps.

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
    Braid
    BraidWord
    Twist
    Tangle
    Uncurl
    Uncross
    BraidedUnsnake
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor
    DualRail
    DualRailBraid
    DualRailTwist
    DualRailCup
    DualRailCap
    Equation

Axioms
------
A ribbon category is a braided pivotal category, such that
the trace of the braid is unitary.

>>> x = Ty('x')
>>> twist_l = Braid(x, x).trace(left=True)
>>> twist_r = Braid(x, x).trace(left=False)
>>> eq = Equation(twist_l >> twist_l[::-1], Id(x), twist_r >> twist_r[::-1])
>>> eq.draw(margins=(.2, 0), doctest='docs/_static/ribbon/twist-untwist.svg')

.. image:: /_static/ribbon/twist-untwist.svg
    :align: center

Equivalently, a ribbon category is a balanced pivotal category, such that
the twist is the trace of the braid :cite:`Selinger10`.
This is made explicit by drawing wires as ribbons,
i.e. two parallel wires with the twist drawn as the double braid.

>>> ribbon_twist = Diagram.twist(x).to_ribbons()
>>> eq = Equation(ribbon_twist, twist_l.to_ribbons())
>>> eq.draw(symbol='$\\\\mapsto$', wire_labels=False,
...     doctest="docs/_static/balanced/ribbon_twist.svg")

.. image:: /_static/balanced/ribbon_twist.svg

A ribbon category is strict whenever the twist is the identity.
Strict ribbon categories have diagrams with knots, i.e. ribbons where the two
parallel wires coincide and the twist is the identity.

>>> eq_strict = Equation(twist_l, Id(x), twist_r)
>>> eq_strict.draw(margins=(.2, .1), doctest='docs/_static/ribbon/strict.svg')

.. image:: /_static/ribbon/strict.svg
    :align: center

Arbitrary ribbon diagrams, with boxes, braids, twists, cups and caps, are
drawn in the dual rail encoding by :meth:`Diagram.to_ribbons`. Every object is
doubled into a coloured ribbon, a braid becomes two ribbons crossing (the one
going under is shadowed), a twist becomes a ribbon turning over and a cup or
cap becomes a ribbon folding back.

>>> y, z = Ty('y'), Ty('z')
>>> f, g = Box('f', x @ y, x @ y), Box('g', x @ y, x @ y)
>>> diagram = (f @ z
...     >> x @ y @ Twist(z)
...     >> x @ Braid(y, z)
...     >> Braid(x, z) @ y
...     >> z @ g
...     >> Braid(z, x) @ y
...     >> x @ Braid(z, y)).trace(left=False)
>>> diagram.to_ribbons().draw(
...     wire_labels=False, doctest='docs/_static/ribbon/dual_rail.svg')

.. image:: /_static/ribbon/dual_rail.svg
    :align: center
"""

from __future__ import annotations

from collections.abc import Iterator
from typing import ClassVar

from networkx import Graph, node_connected_component

from discopy import (
    monoidal, pivotal, balanced, braided, feedback, messages, rewrite, rigid)
from discopy.feedback.closed import balanced as traced
from discopy.abc import RibbonCategory
from discopy.cat import factory
from discopy.drawing import Backend, Drawing
from discopy.drawing.planegraph import between
from discopy.utils import (
    AxiomError, Point, classproperty, factory_key, factory_name, from_tree)


@factory
class Ty(pivotal.Ty, traced.Ty):
    """
    A ribbon type, i.e. a pivotal type and a balanced closed feedback one,
    as a ribbon diagram is of each.

    Its diagrams read as the kappa terms of
    :mod:`~discopy.feedback.balanced`.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = f.to_term()
    >>> assert isinstance(term, feedback.balanced.Kappa) and term.eval() == f
    """


@factory
class Nat(pivotal.Nat, feedback.balanced.Nat, Ty):
    """
    A natural number ``n`` seen as a ribbon type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


class Layer(pivotal.Layer):
    """
    A ribbon layer is a pivotal layer whose plumbing is a :class:`Tangle`
    when it is not the identity.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> tangle = Tangle(Braid(x, y))
    >>> assert Layer(tangle, x) == Layer(Tangle(Braid(x, y) @ x))
    """


@factory
# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Diagram(pivotal.Diagram, traced.Diagram, RibbonCategory):
    """
    A ribbon diagram is a pivotal diagram and a balanced closed feedback
    diagram.

    Parameters:
        inside(Layer) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    plumbing_factory = None
    box_factory: ClassVar[type["Box"]]
    braid_factory: ClassVar[type["Braid"]]
    functor_factory: ClassVar[type["Functor"]]
    cup_factory: ClassVar[type["Cup"]]
    cap_factory: ClassVar[type["Cap"]]
    twist_factory: ClassVar[type["Twist"]]
    tangle_factory: ClassVar[type["Tangle"]]
    layer_factory = Layer
    sum_factory: ClassVar[type["Sum"]]
    dual_rail_factory: ClassVar[type["DualRail"]]

    def cup(self, x, y):
        """
        Post-compose a ribbon diagram with a cup between wires ``x`` and ``y``
        by introducing braids.

        Parameters:
            x : The wire on the left of the cup.
            y : The wire on the right of the cup.
        """
        if min(x, y) < 0 or max(x, y) >= len(self.cod):
            raise ValueError(f'Indices {x, y} are out of range.')
        if x == y:
            raise ValueError(f'A cup joins two distinct wires, got {x, y}.')
        x, y = min(x, y), max(x, y)
        for i in range(x, y - 1):
            braid = self.braid_factory(self.cod[i], self.cod[i + 1])
            self = self >> self.cod[:i] @ braid @ self.cod[i + 2:]
        cup = self.cup_factory(self.cod[y - 1], self.cod[y])
        return self >> self.cod[:y - 1] @ cup @ self.cod[y + 1:]

    def to_ribbons(self, width: float | None = None, colour="gray"):
        """
        Doubles every object and sends the twist to the braid, folding cups
        and caps into a single box.

        Parameters:
            width : The width of a ribbon, i.e. the gap between the two wires
                encoding each object, defaults to the ``ribbon_width`` in
                :data:`discopy.config.DRAWING_DEFAULT`. Set to ``0`` to return
                the diagram as is, i.e. without doubling it into dual rails.
            colour : The name of the colour filling the inside of each ribbon
                (or a function from object to colour name), see
                :func:`~discopy.balanced.double_rail`.

        Example
        -------

        >>> x = Ty('x')
        >>> braided_twist = Diagram.twist(x).to_ribbons()

        .. image:: /_static/balanced/twist_dual_rail.svg
        """
        if width == 0:
            return self
        return self.open_traces().to_braided(width, colour)

    def rewrite_to(self, other: Diagram, left=False) -> rewrite.Rewrite:
        """
        The rewrite of one step from the diagram to ``other``: an
        :class:`Uncurl`, a :class:`BraidedUnsnake`, an :class:`Uncross`, or a
        pivotal, balanced or braided rewrite, see
        :meth:`~discopy.rigid.Diagram.rewrite_to`.

        Parameters:
            other : The diagram to rewrite into.
            left : Passed to :meth:`~discopy.rigid.Diagram.rewrite_to`.

        Example
        -------
        >>> x = Ty('x')
        >>> curl = x @ Cap(x, x.r) >> Braid(x, x) @ x.r >> x @ Cup(x, x.r)
        >>> print(curl.rewrite_to(Twist(x)))
        Uncurl(x)
        >>> snake = x @ Cap(x, x.r) >> x @ Braid(x, x.r) >> Cup(x, x.r) @ x
        >>> print(snake.rewrite_to(Twist(x)[::-1]))
        BraidedUnsnake(x)
        """
        if self.inside != other.inside and all(
                len(layer.boxes) == 1 for layer in self.inside):
            i = next((i for i, (layer, that) in enumerate(
                zip(self.inside, other.inside)) if layer != that),
                min(len(self), len(other)))
            diff = len(self) - len(other)
            if diff in (2, 3):
                for j in (i, i - 1, i - 2):
                    if not 0 <= j <= len(self) - 3:
                        continue
                    for cls in (Uncurl, BraidedUnsnake):
                        try:
                            step = cls.at(self, j)
                        except AxiomError:
                            continue
                        if step.cod == other:
                            return step
            if diff in (0, 1):
                for j in (i, i - 1):
                    if not 0 <= j <= len(self) - 2:
                        continue
                    try:
                        step = Uncross.at(self, j)
                    except AxiomError:
                        continue
                    if step.cod == other:
                        return step
        return super().rewrite_to(other, left)

    def snake_removal(self, left=False) -> Iterator[Diagram]:
        """
        Yield normalisation steps for ribbon and compact diagrams: yanking
        planar snakes (:class:`~discopy.rigid.Unsnake`), curls
        (:class:`Uncurl`), braided snakes (:class:`BraidedUnsnake`), inverse
        braids (:class:`~discopy.braided.Unbraid`), inverse twists
        (:class:`~discopy.balanced.Untwist`), and in compact diagrams crossed
        caps and cups (:class:`Uncross`), interchanging obstructions one
        adjacent layer at a time before calling
        :meth:`~discopy.monoidal.Diagram.normalize`.

        Parameters:
            left : Passed to :meth:`~discopy.monoidal.Diagram.normalize`.

        Example
        -------
        >>> x = Ty('x')
        >>> curl = x @ Cap(x, x.r) >> Braid(x, x) @ x.r >> x @ Cup(x, x.r)
        >>> print(curl.normalization())
        Uncurl(x)
        >>> from discopy import compact
        >>> cx = compact.Ty('x')
        >>> snake = cx @ compact.Cap(cx, cx.r) >> cx @ compact.Swap(cx, cx.r)\\
        ...     >> compact.Cup(cx, cx.r) @ cx
        >>> print(snake.normalization())
        BraidedUnsnake(x)
        """
        def follow(diagram, i, wire):
            for k in range(i + 1, len(diagram)):
                box, off = monoidal.Interchange.tight(
                    diagram.boxes[k], diagram.offsets[k])
                if off <= wire < off + len(box.dom):
                    return k, wire - off
                if off <= wire:
                    wire += len(box.cod) - len(box.dom)
            return len(diagram), wire

        def dependencies(diagram, lo, hi):
            edges = {u: set() for u in range(lo, hi + 1)}
            for u in range(lo, hi):
                box, off = monoidal.Interchange.tight(
                    diagram.boxes[u], diagram.offsets[u])
                for p in range(len(box.cod)):
                    v, _ = follow(diagram, u, off + p)
                    if v <= hi:
                        edges[u].add(v)
                if box.cod:
                    continue
                pos = off
                for v in range(u + 1, hi + 1):
                    vb, vo = monoidal.Interchange.tight(
                        diagram.boxes[v], diagram.offsets[v])
                    if vo < pos < vo + len(vb.dom):
                        edges[u].add(v)
                        break
                    if vo <= pos:
                        pos += len(vb.cod) - len(vb.dom)
            return edges

        def reachable(starts, adj, keep):
            seen, stack = set(), list(starts)
            while stack:
                for nxt in adj[stack.pop()]:
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
            return seen - keep

        def separate(diagram, targets):
            lo, hi, keep = targets[0], targets[-1], set(targets)
            edges = dependencies(diagram, lo, hi)
            rev = {u: set() for u in range(lo, hi + 1)}
            for u, vs in edges.items():
                for v in vs:
                    rev[v].add(u)
            down = reachable(targets[:-1], edges, keep)
            if down & reachable(targets[1:], rev, keep):
                return None
            cur, orig, steps = diagram, list(range(len(diagram))), []
            try:
                for idx in range(lo + 1, hi):
                    if orig[idx] in keep or orig[idx] in down:
                        continue
                    for m in range(idx, orig.index(lo), -1):
                        cur = cur.interchange(m - 1, m)
                        orig[m - 1], orig[m] = orig[m], orig[m - 1]
                        steps.append(cur)
                for idx in range(orig.index(hi) - 1, orig.index(lo), -1):
                    if orig[idx] in keep:
                        continue
                    for m in range(idx, orig.index(hi)):
                        cur = cur.interchange(m, m + 1)
                        orig[m], orig[m + 1] = orig[m + 1], orig[m]
                        steps.append(cur)
            except AxiomError:
                return None
            start = orig.index(lo)
            positions = [orig.index(t) for t in targets]
            if positions != list(range(start, start + len(targets))):
                return None
            return steps, cur, start

        def try_move(diagram, targets, step_cls, shrink_only=False):
            separated = separate(diagram, targets)
            if separated is None:
                return None
            steps, cur, start = separated
            try:
                step = step_cls.at(cur, start)
            except AxiomError:
                return None
            if shrink_only and len(step.cod) >= len(cur):
                return None
            return steps + [step.cod]

        def crossing_at(diagram, i):
            return braided.Unbraid.crossing(
                diagram.boxes[i], diagram.offsets[i]) if i < len(diagram)\
                else None

        def candidates(diagram):
            n, boxes, offsets = len(diagram), diagram.boxes, diagram.offsets
            for cap in range(n):
                if not isinstance(boxes[cap], rigid.Cap):
                    continue
                for leg, cup_p in ((0, 1), (1, 0)):
                    cup, port = follow(diagram, cap, offsets[cap] + leg)
                    if cup < n and port == cup_p\
                            and isinstance(boxes[cup], rigid.Cup):
                        yield (cap, cup), rigid.Unsnake, False
            for cap in range(n):
                if not isinstance(boxes[cap], rigid.Cap):
                    continue
                t0 = follow(diagram, cap, offsets[cap])
                t1 = follow(diagram, cap, offsets[cap] + 1)
                if t0[0] == t1[0] < n and (t0[1], t1[1]) == (0, 1):
                    cross = crossing_at(diagram, t0[0])
                    if cross is not None:
                        for out_p, cup_p in ((0, 1), (1, 0)):
                            cup, cp = follow(diagram, t0[0], cross[0] + out_p)
                            if cup < n and cp == cup_p\
                                    and isinstance(boxes[cup], rigid.Cup):
                                yield (cap, t0[0], cup), BraidedUnsnake, False
                for leg, bp, other in ((0, 1, t1), (1, 0, t0)):
                    b_idx, port = t0 if leg == 0 else t1
                    cross = crossing_at(diagram, b_idx)\
                        if port == bp else None
                    if cross is None:
                        continue
                    o0 = follow(diagram, b_idx, cross[0])
                    o1 = follow(diagram, b_idx, cross[0] + 1)
                    curl_cup, curl_p = o1 if leg == 0 else o0
                    if curl_cup < n and curl_p == leg\
                            and other == (curl_cup, 1 - leg)\
                            and isinstance(boxes[curl_cup], rigid.Cup):
                        yield (cap, b_idx, curl_cup), Uncurl, False
                    if o0[0] == o1[0] < n and (o0[1], o1[1]) == (0, 1)\
                            and isinstance(boxes[o0[0]], rigid.Cup):
                        yield (cap, b_idx, o0[0]), BraidedUnsnake, False
            for a in range(n):
                cross = crossing_at(diagram, a)
                if cross is not None:
                    t0 = follow(diagram, a, cross[0])
                    t1 = follow(diagram, a, cross[0] + 1)
                    if t0[0] == t1[0] < n and (t0[1], t1[1]) == (0, 1):
                        yield (a, t0[0]), braided.Unbraid, False
                elif isinstance(boxes[a], balanced.Twist):
                    b, p = follow(diagram, a, offsets[a])
                    if b < n and p == 0 and boxes[b] == boxes[a][::-1]:
                        yield (a, b), balanced.Untwist, False
            for a in range(n):
                if isinstance(boxes[a], rigid.Cap):
                    off = offsets[a]
                    t0 = follow(diagram, a, off)
                    t1 = follow(diagram, a, off + 1)
                    if t0[0] == t1[0] < n and (t0[1], t1[1]) == (0, 1):
                        yield (a, t0[0]), Uncross, True
                elif (cross := crossing_at(diagram, a)) is not None:
                    t0 = follow(diagram, a, cross[0])
                    t1 = follow(diagram, a, cross[0] + 1)
                    if t0[0] == t1[0] < n and (t0[1], t1[1]) == (0, 1)\
                            and isinstance(boxes[t0[0]], rigid.Cup):
                        yield (a, t0[0]), Uncross, True

        diagram = self
        if any(len(layer.boxes) > 1 for layer in self.inside):
            diagram = self.to_staircases()
            yield diagram
        while True:
            move = next((
                found for targets, step_cls, shrink in candidates(diagram)
                if (found := try_move(
                    diagram, targets, step_cls, shrink)) is not None), None)
            if move is None:
                break
            for step in move:
                yield step
                diagram = step
        for step in monoidal.Diagram.normalize(diagram, left=left):
            yield step  # ty: ignore[invalid-yield]

    normalize = snake_removal


# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Box(pivotal.Box, traced.Box, Diagram):
    """
    A ribbon box is a pivotal and balanced box in a ribbon diagram.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
    """


class Cup(pivotal.Cup, Box):
    """
    A ribbon cup is a pivotal cup in a ribbon diagram.

    Parameters:
        left (Ty) : The atomic type.
        right (Ty) : Its adjoint.
    """


class Cap(pivotal.Cap, Box):
    """
    A ribbon cap is a pivotal cap in a ribbon diagram.

    Parameters:
        left (Ty) : The atomic type.
        right (Ty) : Its adjoint.
    """


class BraidWord(traced.BraidWord, Box):
    """
    A braid word in a ribbon diagram, rotated by a half turn as its braids
    are: crossing ``i`` of ``n`` wires goes to crossing ``n - i``, over
    stays over, and the word is read backwards.

    >>> x, y, z = map(Ty, "xyz")
    >>> braid = BraidWord(x @ y @ z, [1, -2])
    >>> assert braid.r.to_generators() == braid.to_generators().r
    """
    def rotate(self, left=False):
        n, dom = len(self.dom), self.cod.l if left else self.cod.r
        return type(self)(dom, [
            n - i if i > 0 else -n - i for i in self.word[::-1]])

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))

    def tensor(self, *others):
        """
        Tensoring a braid word as :meth:`.braided.BraidWord.tensor` does,
        or as a :class:`Tangle` when a tangle is beside it.

        >>> x = Ty('x')
        >>> braid = BraidWord(x @ x, [1])
        >>> assert braid @ Tangle(Twist(x)) == Tangle(braid @ Twist(x))
        """
        if any(isinstance(other, Tangle) for other in others):
            empty = self.tangle_factory(self.id(self.dom[:0]))
            return empty.tensor(self, *others)
        return super().tensor(*others)


class Braid(traced.Braid, Box):
    """
    A ribbon braid is a balanced braid in a ribbon diagram.

    Parameters:
        left (Ty) : The type on the top left and bottom right.
        right (Ty) : The type on the top right and bottom left.
        is_dagger (bool) : Braiding over or under.
    """

    def rotate(self, left=False):
        """
        The half-turn rotation of a braid is the braid of the adjoints, from
        ``cod.r`` to ``dom.r``, with the same strand over.

        >>> x, y = Ty('x'), Ty('y')
        >>> for braid in [Braid(x, y), Braid(x, y).dagger()]:
        ...     assert (braid.r.dom, braid.r.cod) == (braid.cod.r, braid.dom.r)
        ...     assert braid.r.is_dagger == braid.is_dagger
        """
        del left
        return type(self)(*self.cod.r, is_dagger=self.is_dagger)


class DualRailBraid(balanced.DualRailBraid, Box):
    """
    The crossing of two ribbons in the dual rail encoding of a ribbon swap.

    See also
    --------
    :class:`~discopy.balanced.DualRailBraid`
    """

    def rotate(self, left=False):
        del left
        return type(self)(self.left.r, self.right.r, self.is_dagger)


class DualRailTwist(balanced.DualRailTwist, Box):
    """
    The twist of a ribbon in the dual rail encoding of a ribbon twist.

    See also
    --------
    :class:`~discopy.balanced.DualRailTwist`
    """

    def rotate(self, left=False):
        del left
        return type(self)(self.dom.r, self.is_dagger)


class DualRailCup(Box):
    """
    A cup joining two ribbons in the dual rail encoding, drawn as a single
    constant-width fold. It is only used by :meth:`Diagram.to_ribbons`.

    Parameters:
        left : The ribbon (doubled type) on the outside left.
        right : The ribbon on the outside right.
    """
    serialised_attrs = ("left", "right", "is_dagger")
    z = 0

    def __init__(self, left, right, is_dagger=False):
        self.left, self.right = left, right
        name = type(self).__name__ + f"({left}, {right})"
        Box.__init__(
            self, name, left @ right, type(left)(),
            is_dagger=is_dagger, draw_as_dual_rail_cup=True)

    def __getnewargs__(self):
        """ The arguments of the constructor, which a pickle and a delay read.
        """
        return self.left, self.right, self.is_dagger

    __repr__ = balanced.DualRailBraid.__repr__

    def rotate(self, left=False):
        del left
        return DualRailCap(self.right.r, self.left.r, self.is_dagger)

    def dagger(self):
        return DualRailCap(self.left, self.right, not self.is_dagger)

    to_tree = balanced.DualRailBraid.to_tree

    @classmethod
    def from_tree(cls, tree: dict) -> "DualRailCup":
        """
        Decode a dual rail cup, which :meth:`to_tree` writes with the two
        ribbons it joins.

        >>> from discopy.utils import dumps, loads
        >>> x = Ty('x')
        >>> cup = DualRailCup(x @ x, x.r @ x.r)
        >>> assert loads(dumps(cup)) == cup
        >>> assert loads(dumps(cup.dagger())) == cup.dagger()
        """
        left, right = map(from_tree, (tree['left'], tree['right']))
        return cls(left, right, is_dagger=tree.get('is_dagger', False))


class DualRailCap(Box):
    """
    A cap joining two ribbons in the dual rail encoding, see
    :class:`DualRailCup`.
    """
    serialised_attrs = ("left", "right", "is_dagger")
    z = 0

    def __init__(self, left, right, is_dagger=False):
        self.left, self.right = left, right
        name = type(self).__name__ + f"({left}, {right})"
        Box.__init__(
            self, name, type(left)(), left @ right,
            is_dagger=is_dagger, draw_as_dual_rail_cap=True)

    __getnewargs__ = DualRailCup.__getnewargs__
    __repr__ = DualRailCup.__repr__

    def rotate(self, left=False):
        del left
        return DualRailCup(self.right.r, self.left.r, self.is_dagger)

    def dagger(self):
        return DualRailCup(self.left, self.right, not self.is_dagger)

    to_tree = balanced.DualRailBraid.to_tree

    @classmethod
    def from_tree(cls, tree: dict) -> "DualRailCap":
        """
        Decode a dual rail cap, see :class:`DualRailCup`.

        >>> from discopy.utils import dumps, loads
        >>> x = Ty('x')
        >>> cap = DualRailCap(x @ x, x.r @ x.r)
        >>> assert loads(dumps(cap)) == cap
        >>> assert loads(dumps(cap.dagger())) == cap.dagger()
        """
        left, right = map(from_tree, (tree['left'], tree['right']))
        return cls(left, right, is_dagger=tree.get('is_dagger', False))


class Twist(traced.Twist, Box):
    """
    Balanced twist in a ribbon category.

    Parameters:
        dom (Ty) : The domain of the twist.
        is_dagger (bool) : Whether this is the inverse twist.
    """

    def rotate(self, left=False):
        del left
        return type(self)(self.dom.r, self.is_dagger)


class Tangle(Box):
    """
    A framed oriented tangle, i.e. a morphism of the free ribbon category on
    no boxes, stored as a ribbon diagram of crossings, cups, caps and twists,
    one in each layer, put in a form by sound rewrites alone:

    * a crossing or a twist followed by its inverse is removed,
    * a cap followed by a cup that yanks it straight, a snake, is removed,
    * a generator below one that ends to the left of it is slid up past it,
      unless both are crossings, and a cap only when it is strictly to the
      left, so that two loops one above the other do not swap forever,
    * a run of crossings is the word of its :class:`BraidWord`, i.e. of its
      Garside normal form.

    A closed loop is a scalar, which the free ribbon category does not
    delete: it is kept as data, a cap then a cup in the word, and never
    evaluated. A loop may be knotted, linked with others or twisted, so
    no rewrite takes it out of the word.

    The rewrites stop at a word they leave as it is or, should they
    cycle, at the least word of the cycle by its ``repr``, all of whose
    words are the same tangle. Two tangles in the same form are equal,
    so ``==`` is sound: ``True`` means equal. It is not complete:
    ``False`` does not prove them different, e.g. a twist slid through a
    crossing is not seen to be equal to itself, nor a Reidemeister move 1
    with a twist undone.

    A :class:`Layer` stores a tangle as plumbing, and the identity tangle
    is the identity diagram. :class:`Braid`, :class:`Cup`, :class:`Cap`
    and :class:`Twist` stay generators, and
    :meth:`~discopy.monoidal.Diagram.foliation` fuses runs of them, of
    braid words and of matchings into one tangle.

    Parameters:
        generators : A ribbon diagram of crossings, cups, caps and twists.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> snake = x @ Cap(x.r, x) >> Cup(x, x.r) @ x
    >>> twists = Twist(x) >> Twist(x)[::-1]
    >>> assert (snake >> twists).foliation() == Id(x)
    >>> loop = Cap(x, x.r) >> Twist(x) @ x.r >> Cup(x, x.r)
    >>> assert loop.foliation() == Tangle(loop)
    >>> left = Braid(x, y) @ x >> y @ Braid(x, x) >> Braid(y, x) @ x
    >>> right = x @ Braid(y, x) >> Braid(x, x) @ y >> x @ Braid(x, y)
    >>> assert Tangle(left) == Tangle(right)

    A tangle draws as its generators.

    >>> Tangle(Cap(x, x.r) >> Twist(x) @ x.r >> Braid(x, x.r)).draw(
    ...     doctest='docs/_static/ribbon/tangle.svg', figsize=(2, 3))

    .. image:: /_static/ribbon/tangle.svg
        :align: center
    """
    serialised_attrs = ("generators", )

    def __init__(self, generators: Diagram):
        dom, cod = generators.dom, generators.cod
        self.generators = self.normal_form(generators)
        name = f"Tangle({self.generators})"
        super().__init__(name, dom, cod, draw_as_wires=True)

    @staticmethod
    def letters(diagram: braided.Diagram) -> list:
        """
        The generators of a diagram with their offsets, one after the other,
        those of a tangle, a braid word or a matching unfolded.

        Parameters:
            diagram : A ribbon diagram of plumbing.
        """
        result = []
        for layer in diagram.inside:
            for box, offset in layer.boxes_and_offsets:
                if isinstance(box, (Braid, Cup, Cap, Twist)):
                    result.append((box, offset))
                elif hasattr(box, "to_generators"):
                    result += [(inner, offset + i) for inner, i in
                               Tangle.letters(box.to_generators())]
                else:
                    raise ValueError(messages.NOT_PLUMBING.format(box))
        return result

    @classmethod
    def normal_form(cls, diagram: Diagram) -> Diagram:
        """
        The form of a ribbon diagram of plumbing by the rewrites of
        :class:`Tangle`, one generator in each layer.

        Parameters:
            diagram : A ribbon diagram of plumbing.

        >>> x = Ty('x')
        >>> assert Tangle.normal_form(Braid(x, x) >> Braid(x, x)[::-1])\\
        ...     == Id(x @ x)
        """
        letters, dom, seen = cls.letters(diagram), diagram.dom, []
        while letters not in seen:
            seen.append(letters)
            letters = cls.rewrite(letters, dom)
        letters = min(seen[seen.index(letters):], key=repr)
        result = diagram.id(dom)
        for box, offset in letters:
            cod = result.cod
            result >>= cod[:offset] @ box @ cod[offset + len(box.dom):]
        return result

    @staticmethod
    def rewrite(letters: list, dom: Ty) -> list:
        """ One step of each rewrite of :class:`Tangle`, see its docstring. """
        for k, ((f, i), (g, j)) in enumerate(zip(letters, letters[1:])):
            if i == j and isinstance(f, (Braid, Twist)) and g == f.dagger()\
                    or isinstance(f, Cap) and isinstance(g, Cup)\
                    and j in (i - 1, i + 1):
                return letters[:k] + letters[k + 2:]
            if j + len(g.dom) <= i and (g.dom or j < i) and not (
                    isinstance(f, Braid) and isinstance(g, Braid)):
                moved = (f, i - len(g.dom) + len(g.cod))
                return letters[:k] + [(g, j), moved] + letters[k + 2:]
        typ, start, result = dom, None, []
        for k, (box, offset) in enumerate(letters + [(None, 0)]):
            if isinstance(box, Braid):
                start = (k, typ) if start is None else start
            elif start is not None:
                (begin, before), start = start, None
                word = [-i - 1 if f.is_dagger else i + 1
                        for f, i in letters[begin:k]]
                braid = BraidWord(before, word).to_generators()
                result += [(f, i) for f, i in Tangle.letters(braid)]
            if box is None:
                break
            if not isinstance(box, Braid):
                result.append((box, offset))
            typ = typ[:offset] @ box.cod @ typ[offset + len(box.dom):]
        return result

    @classmethod
    def from_layer(cls, layer: Layer) -> Tangle | None:
        """
        The tangle of a layer of types and plumbing, ``None`` when it has a
        generator other than a crossing, a cup, a cap or a twist.

        Parameters:
            layer : The layer.

        >>> x = Ty('x')
        >>> assert Tangle.from_layer(Layer(x, Twist(x)))\\
        ...     == Tangle(x @ Twist(x))
        """
        diagram = Diagram((layer, ), layer.dom, layer.cod)
        try:
            return cls(diagram)
        except ValueError:
            return None

    def compose(self, other: Tangle) -> Tangle:
        """
        The tangle of ``self`` then ``other``.

        Parameters:
            other : The tangle below.
        """
        return type(self)(self.generators >> other.generators)

    def to_generators(self) -> Diagram:
        """
        The crossings, cups, caps and twists of the tangle.

        >>> x = Ty('x')
        >>> assert Tangle(Twist(x)).to_generators() == Twist(x)
        """
        return self.generators

    @property
    def is_identity(self) -> bool:
        """
        Whether the tangle is the identity, as far as its form shows.

        >>> x = Ty('x')
        >>> assert Tangle(Twist(x) >> Twist(x)[::-1]).is_identity
        """
        return not self.generators.inside

    def setoid(self):
        if self.is_identity:
            return (), self.dom, self.cod
        return factory_key(type(self)), self.dom, self.cod, tuple(
            (box, offset) for layer in self.generators.inside
            for box, offset in layer.boxes_and_offsets)

    def __getnewargs__(self):
        return (self.generators, )

    def __repr__(self):
        return f"{factory_name(type(self))}({self.generators!r})"

    def __str__(self):
        return f"Tangle({self.generators})"

    def to_drawing(self):
        """ Draw as its generators. """
        return self.generators.to_drawing()

    def to_tree(self) -> dict:
        """
        Serialise a tangle by its generators.

        >>> from discopy.utils import dumps, loads
        >>> x = Ty('x')
        >>> tangle = Tangle(Cap(x, x.r) >> Twist(x) @ x.r)
        >>> assert loads(dumps(tangle)) == tangle
        """
        return dict(factory=factory_name(type(self)),
                    generators=self.generators.to_tree())

    @classmethod
    def from_tree(cls, tree: dict) -> Tangle:
        return cls(from_tree(tree['generators']))

    def dagger(self) -> Tangle:
        return type(self)(self.generators.dagger())

    def rotate(self, left=False):
        return type(self)(self.generators.rotate(left))

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))

    def tensor(self, *others):
        """
        Tensoring a tangle with tangles, braid words and types gives one
        wider tangle.
        A generator interrupts the run, from which point the layers are
        those of an ordinary :meth:`.monoidal.Diagram.tensor`.

        >>> x = Ty('x')
        >>> assert Tangle(Twist(x)).tensor(x) == Tangle(Twist(x) @ x)
        """
        generators, i = self.generators, 0
        while i < len(others) and (
                isinstance(others[i], (Tangle, BraidWord, Ty))
                or isinstance(others[i], Diagram) and not others[i].inside):
            other, i = others[i], i + 1
            generators = generators @ (
                other.to_generators() if isinstance(other, (
                    Tangle, BraidWord)) else other)
        result = self if i == 0 else self.tangle_factory(generators)
        rest = others[i:]
        return result if not rest\
            else super(Tangle, result).tensor(*rest)

    def __rmatmul__(self, other):
        if not isinstance(other, Ty):
            return super().__rmatmul__(other)
        return self.tangle_factory(other @ self.generators)


class Sum(pivotal.Sum, traced.Sum, Box):
    """
    A ribbon sum is a sum of ribbon diagrams.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.
    """


class Functor(pivotal.Functor, traced.Functor):
    """
    A ribbon functor is both a pivotal functor and a balanced functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) :
            Map from atomic :class:`Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain of the functor.
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Tangle):
            result = self(other.to_generators())
            return result.merge_layers()\
                if isinstance(result, Diagram) else result
        if isinstance(other, Braid):
            return balanced.Functor.__call__(self, other)
        return pivotal.Functor.__call__(self, other)


class DualRail(balanced.DualRail, Functor):
    """
    The functor sending a ribbon diagram to its dual rail encoding, extending
    :class:`~discopy.balanced.DualRail` with the folding of :class:`Cup` and
    :class:`Cap` into a single box each and the doubling of a generator into a
    box on the rails of its ribbons.

    See also
    --------
    :meth:`Diagram.to_ribbons`
    """
    cod = Diagram
    dual_rail_twist_factory = DualRailTwist
    dual_rail_braid_factory = DualRailBraid

    def __call__(self, other):
        if isinstance(other, Cup):
            return DualRailCup(self(other.dom[:1]), self(other.dom[1:]))
        if isinstance(other, Cap):
            return DualRailCap(self(other.cod[:1]), self(other.cod[1:]))
        if isinstance(other, (balanced.Braid, Twist)):
            return super().__call__(other)  # A single dual rail box crossing.
        if isinstance(other, (Tangle, BraidWord)):
            return Functor.__call__(self, other)
        if isinstance(other, Box) and not other.time_step\
                and not other.args and not isinstance(
                    other, (Sum, feedback.Wait)):
            # A generator is doubled into a box on the rails of its ribbons;
            # self doubles its domain and codomain per object.
            return Box(other.name, self(other.dom), self(other.cod),
                       is_dagger=other.is_dagger)
        return super().__call__(other)


Feedback, Feedforward, Trace, Wait = feedback.structural_boxes(Diagram, Box)
Diagram.box_factory = Box
Diagram.braid_factory, Diagram.functor_factory = Braid, Functor
Diagram.braid_word_factory = BraidWord
Diagram.cup_factory, Diagram.cap_factory = Cup, Cap
Diagram.twist_factory = Twist
Diagram.sum_factory = Sum
Diagram.dual_rail_factory = DualRail
Diagram.tangle_factory = Tangle
Diagram.plumbing_factory = classproperty(lambda cls: cls.tangle_factory)
Layer.plumbing = (Ty, Tangle, BraidWord)
Rewrite = rewrite.Rewrite[Diagram]


class Uncurl[category](rewrite.Step):
    """
    A curl yanked into a twist, or into a wire in a compact category: the
    instance of ``yanking`` of :class:`~discopy.abc.BalancedTracedCategory`,
    the first Reidemeister move, a step of the rewrites of the ``category``,
    that of ``x`` when not given.

    Parameters:
        x : The type of the wire.
        left : Whether the curl loops on the left of the wire, else right.
        inverse : Whether the braid in the curl is reversed, giving the
            inverse twist.
        is_dagger : Whether the step goes the other way, from the twist or
            wire to the curl.

    Example
    -------
    >>> x = Ty('x')
    >>> step = Uncurl(x)
    >>> print(step.dom, "|", step.cod)
    x @ Cap(x, x.r) >> Braid(x, x) @ x.r >> x @ Cup(x, x.r) | Twist(x)
    >>> print(Uncurl(x, left=True, inverse=True).cod)
    Twist(x)[::-1]
    >>> assert step.frame(0) == step.dom.to_drawing()
    >>> assert step.frame(1) == step.cod.to_drawing()
    >>> _ = step.to_gif(tween=8, timestep=80, loop=True,
    ...     doctest="docs/_static/ribbon/uncurl.gif")

    .. image:: /_static/ribbon/uncurl.gif
        :align: center

    In :mod:`~discopy.compact`, the twist is the identity so a curl yanks
    straight into a wire:

    >>> from discopy import compact
    >>> cx = compact.Ty('x')
    >>> print(Uncurl(cx).dom, "|", Uncurl(cx).cod)
    x @ Cap(x, x.r) >> Permutation(x @ x @ x.r, [1, 0, 2]) >> x @ Cup(x, x.r) \
| Id(x)
    """
    serialised_attrs = ("x", "*", "left", "inverse", "is_dagger")

    @classmethod
    def subscript_bases(cls, category) -> tuple[type, ...]:
        """ The steps of the category, of which an uncurl is one. """
        return (rewrite.Step[category], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of ``x``, or ribbon diagrams by default. """
        x = args[0] if args else kwargs.get("x")
        return rewrite.Step.diagram_of(x, Diagram)

    def __init__(self, x: Ty, *, left=False, inverse=False, is_dagger=False):
        self.x, self.left, self.inverse = x, left, inverse
        braid = self.category.braid(x, x)
        braid = braid[::-1] if inverse else braid
        twist = self.category.twist(x)
        twist = twist[::-1] if inverse else twist
        if left:
            curl = self.category.caps(x.r, x) @ x >> x.r @ braid\
                >> self.category.cups(x.r, x) @ x
        else:
            curl = x @ self.category.caps(x, x.r) >> braid @ x.r\
                >> x @ self.category.cups(x, x.r)
        rewrite.Step.__init__(
            self, f"Uncurl({x}{self.flags})",
            *((twist, curl) if is_dagger else (curl, twist)),
            is_dagger=is_dagger)

    @property
    def flags(self) -> str:
        """ The arguments ``left`` and ``inverse`` that are not default. """
        return (", left=True" if self.left else "")\
            + (", inverse=True" if self.inverse else "")

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"ribbon.Uncurl({self.x!r}{self.flags})"

    def dagger(self) -> Uncurl:
        return type(self)(self.x, left=self.left, inverse=self.inverse,
                          is_dagger=not self.is_dagger)

    @staticmethod
    def shrink(source: Drawing, target: Drawing, t: float) -> Drawing:
        """
        Shrink a drawing of cups, caps and crossings along each strand into
        ``target``, keeping the layer order throughout: to the bottom of each
        wire when ``target`` has no boxes (e.g. an identity wire, whose height
        goes to zero), or to the middle height of ``target`` when it has boxes
        (e.g. a twist).
        """
        if t == 0:
            return source
        if t == 1:
            return target
        has_boxes = bool(target.boxes)
        top_y = target.height if has_boxes else 0
        mid_y = target.height / 2 if has_boxes else 0
        strands = Graph()
        strands.add_nodes_from(source.nodes)
        for u, v in source.edges:
            if not any(n.kind == "box" and n.box.is_crossing for n in (u, v)):
                strands.add_edge(u, v)
        for node in source.box_nodes:
            if node.box.is_crossing:
                strands.add_edges_from(Backend.crossing_wires(node))
        end = {}
        for node in source.dom_nodes:
            x = target.positions[node].x
            for other in node_connected_component(strands, node):
                y = top_y if other.kind == "dom"\
                    else 0 if other.kind == "cod" else mid_y
                end[other] = Point(x, y)
        for node in source.box_nodes:
            if node not in end:
                ports = [end[port] for port in source.graph.predecessors(node)]
                end[node] = Point(
                    sum(p.x for p in ports) / len(ports), mid_y)
        result = source.relabel_nodes(positions={
            node: between(p, end[node], t)
            for node, p in source.positions.items()}).resized(
                source, target, t)
        if not has_boxes:
            result.height = (1 - t) * source.height
        return result

    def frame(self, t: float) -> Drawing:
        """
        The curl shrinks into the twist or wire along its strand, see
        :meth:`shrink`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        return self.shrink(self.dom.to_drawing(), self.cod.to_drawing(), t)

    @classmethod
    def at(cls, diagram: Diagram, i: int) -> rewrite.Rewrite:
        """
        The uncurl of the cap, braid and cup at layers ``i``, ``i + 1`` and
        ``i + 2`` of a diagram with one box in each layer, whiskered by the
        rest.

        Parameters:
            diagram : The diagram to rewrite.
            i : The layer of the cap.

        Raises:
            AxiomError : When the three layers are not a curl.

        Example
        -------
        >>> x, y = Ty('x'), Ty('y')
        >>> curl = y @ x @ Cap(x, x.r) >> y @ Braid(x, x) @ x.r\\
        ...     >> y @ x @ Cup(x, x.r)
        >>> print(Uncurl.at(curl, 0))
        y @ Uncurl(x)
        >>> Uncurl.at(Braid(x, y) >> Braid(y, x), 0)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Layers 0 to 2 are not a curl.
        """
        factory_ = cls if cls.category is not None else cls[diagram.factory]
        if i + 2 < len(diagram) and all(
                len(diagram.inside[j].boxes) == 1 for j in range(i, i + 3)):
            cap, mid, cup = diagram.boxes[i:i + 3]
            c, mid_off, u = diagram.offsets[i:i + 3]
            crossing = braided.Unbraid.crossing(mid, mid_off)
            if isinstance(cap, rigid.Cap) and crossing is not None\
                    and isinstance(cup, rigid.Cup):
                b, _, _, is_dagger = crossing
                match = (False, b) if c == b + 1 == u\
                    else (True, c) if b == c + 1 and u == c\
                    else None
                if match is not None:
                    left, start = match
                    wires = diagram.inside[i].dom
                    step = factory_(
                        wires[start:start + 1], left=left, inverse=is_dagger)
                    outside = (wires[:start] or None,
                               wires[start + 1:] or None)
                    if diagram[i:i + 3] == step.whisker(
                            left=outside[0], right=outside[1]).dom:
                        return step.whisker(
                            diagram[:i], diagram[i + 3:], *outside)
        raise AxiomError(messages.NOT_A_CURL.format(i, i + 2))


class Uncross[category](rewrite.Step):
    """
    A cap followed by a braid, or a braid followed by a cup, uncrossed into a
    plain cap or cup (and a twist in a ribbon category): the instance of
    ``reidemeister_1_cap`` and ``reidemeister_1_cup`` of
    :class:`~discopy.abc.CompactCategory`, a step of the rewrites of the
    ``category``, that of ``x`` when not given.

    Parameters:
        x : The left type of the crossed cap, or of the braid above the cup.
        cup : Whether to uncross a cup, else a cap.
        inverse : Whether the braid is reversed, giving the positive twist.
        is_dagger : Whether the step goes the other way.

    Example
    -------
    >>> from discopy import compact
    >>> cx = compact.Ty('x')
    >>> step = Uncross(cx)
    >>> print(step.dom, "|", step.cod)
    Cap(x, x.r) >> Swap(x, x.r) | Cap(x.r, x)
    >>> print(Uncross(cx, cup=True).dom, "|", Uncross(cx, cup=True).cod)
    Swap(x, x.r) >> Cup(x.r, x) | Cup(x, x.r)
    >>> _ = step.to_gif(tween=8, timestep=80, loop=True,
    ...     doctest="docs/_static/ribbon/uncross.gif")

    .. image:: /_static/ribbon/uncross.gif
        :align: center

    In :mod:`~discopy.ribbon`, uncrossing leaves a twist on one leg:

    >>> x = Ty('x')
    >>> print(Uncross(x).cod)
    Cap(x.r, x) >> x.r @ Twist(x)[::-1]
    >>> print(Uncross(x, cup=True, inverse=True).cod)
    Twist(x) @ x.r >> Cup(x, x.r)
    """
    serialised_attrs = ("x", "*", "cup", "inverse", "is_dagger")

    @classmethod
    def subscript_bases(cls, category) -> tuple[type, ...]:
        """ The steps of the category, of which an uncross is one. """
        return (rewrite.Step[category], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of ``x``, or ribbon diagrams by default. """
        x = args[0] if args else kwargs.get("x")
        return rewrite.Step.diagram_of(x, Diagram)

    def __init__(self, x: Ty, *, cup=False, inverse=False, is_dagger=False):
        self.x, self.cup, self.inverse = x, cup, inverse
        braid = self.category.braid(x.r, x)[::-1] if inverse\
            else self.category.braid(x, x.r)
        twist = self.category.twist(x) if inverse\
            else self.category.twist(x)[::-1]
        if cup:
            crossed = braid >> self.category.cups(x.r, x)
            plain = twist @ x.r >> self.category.cups(x, x.r)
        else:
            crossed = self.category.caps(x, x.r) >> braid
            plain = self.category.caps(x.r, x) >> x.r @ twist
        rewrite.Step.__init__(
            self, f"Uncross({x}{self.flags})",
            *((plain, crossed) if is_dagger else (crossed, plain)),
            is_dagger=is_dagger)

    @property
    def flags(self) -> str:
        """ The arguments ``cup`` and ``inverse`` that are not default. """
        return (", cup=True" if self.cup else "")\
            + (", inverse=True" if self.inverse else "")

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"ribbon.Uncross({self.x!r}{self.flags})"

    def dagger(self) -> Uncross:
        return type(self)(self.x, cup=self.cup, inverse=self.inverse,
                          is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        The crossing pinches into the apex of the cap or cup while the free
        legs open into the uncrossed bend.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        crossed, plain = self.dom.to_drawing(), self.cod.to_drawing()
        if t == 0:
            return crossed
        if t == 1:
            return plain
        apex = Point(plain.width / 2, .5 if self.cup else plain.height - .5)
        target = {}
        if self.cup:
            for node in crossed.dom_nodes:
                p = plain.positions[node]
                target[node] = p
                for port in crossed.graph.successors(node):
                    target[port] = Point(p.x, apex.y)
        else:
            for node in crossed.cod_nodes:
                p = plain.positions[node]
                target[node] = p
                for port in crossed.graph.predecessors(node):
                    target[port] = Point(p.x, apex.y)
        return crossed.relabel_nodes(positions={
            node: between(p, target.get(node, apex), t)
            for node, p in crossed.positions.items()}).resized(
                crossed, plain, t)

    @classmethod
    def at(cls, diagram: Diagram, i: int) -> rewrite.Rewrite:
        """
        The uncross of the cap and braid, or braid and cup, at layers ``i``
        and ``i + 1`` of a diagram with one box in each layer, whiskered by
        the rest.

        Parameters:
            diagram : The diagram to rewrite.
            i : The layer of the first box.

        Raises:
            AxiomError : When the two layers are not a crossed cap or cup.

        Example
        -------
        >>> from discopy import compact
        >>> x, y = compact.Ty('x'), compact.Ty('y')
        >>> diagram = y @ compact.Cap(x, x.r) >> y @ compact.Swap(x, x.r)
        >>> print(Uncross.at(diagram, 0))
        y @ Uncross(x)
        >>> Uncross.at(compact.Swap(x, y) >> compact.Swap(y, x), 0)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Layers 0 and 1 are not a crossed cap or cup.
        """
        factory_ = cls if cls.category is not None else cls[diagram.factory]
        if i + 1 < len(diagram) and all(
                len(diagram.inside[j].boxes) == 1 for j in (i, i + 1)):
            first, second = diagram.boxes[i:i + 2]
            off0, off1 = diagram.offsets[i:i + 2]
            wires = diagram.inside[i].dom
            step, outside = None, (None, None)
            if isinstance(first, rigid.Cap):
                crossing = braided.Unbraid.crossing(second, off1)
                if crossing is not None and crossing[0] == off0:
                    step = factory_(
                        first.cod[:1], cup=False, inverse=crossing[3])
                    outside = (wires[:off0] or None, wires[off0:] or None)
            elif isinstance(second, rigid.Cup):
                crossing = braided.Unbraid.crossing(first, off0)
                if crossing is not None and crossing[0] == off1:
                    step = factory_(
                        wires[off1:off1 + 1], cup=True, inverse=crossing[3])
                    outside = (wires[:off1] or None, wires[off1 + 2:] or None)
            if step is not None and diagram[i:i + 2] == step.whisker(
                    left=outside[0], right=outside[1]).dom:
                return step.whisker(
                    diagram[:i], diagram[i + 2:], *outside)
        raise AxiomError(messages.NOT_A_CROSSED_BEND.format(i, i + 1))


class BraidedUnsnake[category](rewrite.Step):
    """
    A braided snake yanked into a twist, or into a wire in a compact
    category: a snake whose cap or cup crosses itself, a step of the rewrites
    of the ``category``, that of ``x`` when not given.

    Parameters:
        x : The type of the wire.
        left : Whether the cap is on the left of the wire, else right.
        cap : Whether the crossing sits on the cap, else on the cup.
        inverse : Whether the braid is reversed, giving the positive twist.
        is_dagger : Whether the step goes the other way.

    Example
    -------
    >>> from discopy import compact
    >>> cx = compact.Ty('x')
    >>> step = BraidedUnsnake(cx)
    >>> print(step.dom, "|", step.cod)
    x @ Cap(x, x.r) >> Permutation(x @ x @ x.r, [0, 2, 1]) >> Cup(x, x.r) @ x \
| Id(x)
    >>> _ = step.to_gif(tween=8, timestep=80, loop=True,
    ...     doctest="docs/_static/ribbon/braided-unsnake.gif")

    .. image:: /_static/ribbon/braided-unsnake.gif
        :align: center

    In :mod:`~discopy.ribbon`, yanking a braided snake leaves a twist:

    >>> x = Ty('x')
    >>> print(BraidedUnsnake(x, left=True, cap=False).dom)
    Cap(x, x.r) @ x >> x @ Braid(x.r, x) >> x @ Cup(x, x.r)
    >>> print(BraidedUnsnake(x, left=True, cap=False).cod)
    Twist(x)[::-1]
    """
    serialised_attrs = ("x", "*", "left", "cap", "inverse", "is_dagger")

    @classmethod
    def subscript_bases(cls, category) -> tuple[type, ...]:
        """ The steps of the category, of which a braided unsnake is one. """
        return (rewrite.Step[category], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of ``x``, or ribbon diagrams by default. """
        x = args[0] if args else kwargs.get("x")
        return rewrite.Step.diagram_of(x, Diagram)

    # pylint: disable-next=too-many-arguments  # snake orientation flags
    def __init__(self, x: Ty, *, left=False, cap=True, inverse=False,
                 is_dagger=False):
        self.x, self.left, self.cap, self.inverse = x, left, cap, inverse
        twist = self.category.twist(x) if inverse\
            else self.category.twist(x)[::-1]

        def crossing(a, b):
            return self.category.braid(b, a)[::-1] if inverse\
                else self.category.braid(a, b)

        if left and cap:
            snake = self.category.caps(x.r, x) @ x >> crossing(x.r, x) @ x\
                >> x @ self.category.cups(x.r, x)
        elif left:
            snake = self.category.caps(x, x.r) @ x >> x @ crossing(x.r, x)\
                >> x @ self.category.cups(x, x.r)
        elif cap:
            snake = x @ self.category.caps(x, x.r) >> x @ crossing(x, x.r)\
                >> self.category.cups(x, x.r) @ x
        else:
            snake = x @ self.category.caps(x.r, x) >> crossing(x, x.r) @ x\
                >> self.category.cups(x.r, x) @ x
        rewrite.Step.__init__(
            self, f"BraidedUnsnake({x}{self.flags})",
            *((twist, snake) if is_dagger else (snake, twist)),
            is_dagger=is_dagger)

    @property
    def flags(self) -> str:
        """ The arguments ``left``, ``cap`` and ``inverse`` not default. """
        return (", left=True" if self.left else "")\
            + (", cap=False" if not self.cap else "")\
            + (", inverse=True" if self.inverse else "")

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"ribbon.BraidedUnsnake({self.x!r}{self.flags})"

    def dagger(self) -> BraidedUnsnake:
        return type(self)(self.x, left=self.left, cap=self.cap,
                          inverse=self.inverse, is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        The braided snake straightens and shrinks along its strand, see
        :meth:`Uncurl.shrink`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        return Uncurl.shrink(self.dom.to_drawing(), self.cod.to_drawing(), t)

    @classmethod
    def at(cls, diagram: Diagram, i: int) -> rewrite.Rewrite:
        """
        The braided unsnake of the cap, braid and cup at layers ``i``,
        ``i + 1`` and ``i + 2`` of a diagram with one box in each layer,
        whiskered by the rest.

        Parameters:
            diagram : The diagram to rewrite.
            i : The layer of the cap.

        Raises:
            AxiomError : When the three layers are not a braided snake.

        Example
        -------
        >>> from discopy import compact
        >>> x, y = compact.Ty('x'), compact.Ty('y')
        >>> snake = y @ x @ compact.Cap(x, x.r)\\
        ...     >> y @ x @ compact.Swap(x, x.r)\\
        ...     >> y @ compact.Cup(x, x.r) @ x
        >>> print(BraidedUnsnake.at(snake, 0))
        y @ BraidedUnsnake(x)
        >>> BraidedUnsnake.at(compact.Swap(x, y) >> compact.Swap(y, x), 0)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Layers 0 to 2 are not a braided snake.
        """
        factory_ = cls if cls.category is not None else cls[diagram.factory]
        if i + 2 < len(diagram) and all(
                len(diagram.inside[j].boxes) == 1 for j in range(i, i + 3)):
            cap_box, mid, cup_box = diagram.boxes[i:i + 3]
            c, mid_off, u = diagram.offsets[i:i + 3]
            crossing = braided.Unbraid.crossing(mid, mid_off)
            if isinstance(cap_box, rigid.Cap) and crossing is not None\
                    and isinstance(cup_box, rigid.Cup):
                b, _, _, is_dagger = crossing
                match = (
                    (False, True, u, cap_box.cod[:1]) if c == b == u + 1
                    else (False, False, u, cap_box.cod[1:])
                    if c == u + 1 and b == u
                    else (True, True, c, cap_box.cod[1:])
                    if u == c + 1 and b == c
                    else (True, False, c, cap_box.cod[:1])
                    if u == b == c + 1 else None)
                if match is not None:
                    left, cap, start, x = match
                    step = factory_(
                        x, left=left, cap=cap, inverse=is_dagger)
                    wires = diagram.inside[i].dom
                    outside = (wires[:start] or None,
                               wires[start + 1:] or None)
                    if diagram[i:i + 3] == step.whisker(
                            left=outside[0], right=outside[1]).dom:
                        return step.whisker(
                            diagram[:i], diagram[i + 3:], *outside)
        raise AxiomError(messages.NOT_A_BRAIDED_SNAKE.format(i, i + 2))


Id = Diagram.id


class Equation(pivotal.Equation):
    """ The :class:`pivotal.Equation` of ribbon diagrams. """


Bubble = Box.from_args
