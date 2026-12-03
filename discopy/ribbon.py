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

>>> x = Ty("x")
>>> twist_l = Braid(x, x).trace(left=True)
>>> twist_r = Braid(x, x).trace(left=False)
>>> eq = Equation(twist_l >> twist_l[::-1], Id(x), twist_r >> twist_r[::-1])
>>> eq.draw(margins=(.2, 0), doctest="docs/_static/ribbon/twist-untwist.svg")

.. image:: /_static/ribbon/twist-untwist.svg
    :align: center

Equivalently, a ribbon category is a balanced pivotal category, such that
the twist is the trace of the braid :cite:`Selinger10`.
This is made explicit by drawing wires as ribbons,
i.e. two parallel wires with the twist drawn as the double braid.

>>> ribbon_twist = Diagram.twist(x).to_ribbons()
>>> eq = Equation(ribbon_twist, twist_l.to_ribbons())
>>> eq.draw(symbol="$\\\\mapsto$", wire_labels=False,
...     doctest="docs/_static/balanced/ribbon_twist.svg")

.. image:: /_static/balanced/ribbon_twist.svg

A ribbon category is strict whenever the twist is the identity.
Strict ribbon categories have diagrams with knots, i.e. ribbons where the two
parallel wires coincide and the twist is the identity.

>>> eq_strict = Equation(twist_l, Id(x), twist_r)
>>> eq_strict.draw(margins=(.2, .1), doctest="docs/_static/ribbon/strict.svg")

.. image:: /_static/ribbon/strict.svg
    :align: center

Arbitrary ribbon diagrams, with boxes, braids, twists, cups and caps, are
drawn in the dual rail encoding by :meth:`Diagram.to_ribbons`. Every object is
doubled into a coloured ribbon, a braid becomes two ribbons crossing (the one
going under is shadowed), a twist becomes a ribbon turning over and a cup or
cap becomes a ribbon folding back.

>>> y, z = Ty("y"), Ty("z")
>>> f, g = Box("f", x @ y, x @ y), Box("g", x @ y, x @ y)
>>> diagram = (f @ z
...     >> x @ y @ Twist(z)
...     >> x @ Braid(y, z)
...     >> Braid(x, z) @ y
...     >> z @ g
...     >> Braid(z, x) @ y
...     >> x @ Braid(z, y)).trace(left=False)
>>> diagram.to_ribbons().draw(
...     wire_labels=False, doctest="docs/_static/ribbon/dual_rail.svg")

.. image:: /_static/ribbon/dual_rail.svg
    :align: center
"""

from __future__ import annotations

from typing import ClassVar

from discopy import pivotal, balanced, braided, feedback, messages
from discopy.feedback.closed import balanced as traced
from discopy.abc import RibbonCategory
from discopy.cat import factory
from discopy.utils import classproperty, factory_key, factory_name, from_tree


@factory
class Ty(pivotal.Ty, traced.Ty):
    """
    A ribbon type, i.e. a pivotal type and a balanced closed feedback one,
    as a ribbon diagram is of each.

    Its diagrams read as the kappa terms of
    :mod:`~discopy.feedback.balanced`.

    Example
    -------
    >>> x = Ty("x")
    >>> f = Box("f", x, x)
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
    >>> x, y = Ty("x"), Ty("y")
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
            raise ValueError(f"Indices {x, y} are out of range.")
        if x == y:
            raise ValueError(f"A cup joins two distinct wires, got {x, y}.")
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

        >>> x = Ty("x")
        >>> braided_twist = Diagram.twist(x).to_ribbons()

        .. image:: /_static/balanced/twist_dual_rail.svg
        """
        if width == 0:
            return self
        return self.open_traces().to_braided(width, colour)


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

        >>> x = Ty("x")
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

        >>> x, y = Ty("x"), Ty("y")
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
        >>> x = Ty("x")
        >>> cup = DualRailCup(x @ x, x.r @ x.r)
        >>> assert loads(dumps(cup)) == cup
        >>> assert loads(dumps(cup.dagger())) == cup.dagger()
        """
        left, right = map(from_tree, (tree["left"], tree["right"]))
        return cls(left, right, is_dagger=tree.get("is_dagger", False))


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
        >>> x = Ty("x")
        >>> cap = DualRailCap(x @ x, x.r @ x.r)
        >>> assert loads(dumps(cap)) == cap
        >>> assert loads(dumps(cap.dagger())) == cap.dagger()
        """
        left, right = map(from_tree, (tree["left"], tree["right"]))
        return cls(left, right, is_dagger=tree.get("is_dagger", False))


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
    >>> x, y = Ty("x"), Ty("y")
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
    ...     doctest="docs/_static/ribbon/tangle.svg", figsize=(2, 3))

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

        >>> x = Ty("x")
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

        >>> x = Ty("x")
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

        >>> x = Ty("x")
        >>> assert Tangle(Twist(x)).to_generators() == Twist(x)
        """
        return self.generators

    @property
    def is_identity(self) -> bool:
        """
        Whether the tangle is the identity, as far as its form shows.

        >>> x = Ty("x")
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
        >>> x = Ty("x")
        >>> tangle = Tangle(Cap(x, x.r) >> Twist(x) @ x.r)
        >>> assert loads(dumps(tangle)) == tangle
        """
        return dict(factory=factory_name(type(self)),
                    generators=self.generators.to_tree())

    @classmethod
    def from_tree(cls, tree: dict) -> Tangle:
        return cls(from_tree(tree["generators"]))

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

        >>> x = Ty("x")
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

Id = Diagram.id


class Equation(pivotal.Equation):
    """ The :class:`pivotal.Equation` of ribbon diagrams. """


Bubble = Box.from_args
