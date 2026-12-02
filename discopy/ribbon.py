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
    Diagram
    Box
    Cup
    Cap
    BraidWord
    Braid
    Twist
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

from typing import ClassVar

from discopy import pivotal, balanced, feedback
from discopy.feedback.closed import balanced as traced
from discopy.abc import RibbonCategory
from discopy.cat import factory
from discopy.utils import from_tree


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

Id = Diagram.id


class Equation(pivotal.Equation):
    """ The :class:`pivotal.Equation` of ribbon diagrams. """


Bubble = Box.from_args
