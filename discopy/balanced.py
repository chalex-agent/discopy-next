# -*- coding: utf-8 -*-

"""
The free balanced category, i.e. diagrams with braids and a twist.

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
    BraidWord
    Braid
    Twist
    Untwist
    Ribbon
    DualRailBraid
    DualRailTwist
    Sum
    Functor
    TermBase
    Variable
    Constant
    Application
    Kappa
    DualRail
    Equation

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        double_rail

The dual rail encoding :meth:`Diagram.to_braided` doubles every wire of a
balanced diagram into its two rails, see :class:`DualRail` and
:func:`double_rail`.

Axioms
------
The axiom for the twist holds on the nose.

>>> x, y = Ty('x'), Ty('y')
>>> assert Diagram.twist(x @ y) == (Braid(x, y)
...     >> Twist(y) @ Twist(x) >> Braid(y, x))
>>> Diagram.twist(x @ y).draw(doctest="docs/_static/balanced/twist.svg")

.. image:: /_static/balanced/twist.svg
"""

from __future__ import annotations

from copy import copy
from dataclasses import dataclass

from networkx import Graph, node_connected_component

from discopy import (
    config, monoidal, braided, cmap, hypergraph, messages, rewrite)
from discopy.abc import BalancedCategory
from discopy.cat import factory, kappa_calculus
from discopy.drawing import Backend, Drawing
from discopy.drawing.planegraph import between
from discopy.monoidal import Colour
from discopy.utils import (
    AxiomError, Point, assert_isatomic, factory_name, from_tree)


@dataclass(frozen=True)
class Ribbon(Colour):
    """
    The coloured region between the two rails of a ribbon in the dual rail
    drawing of a balanced or ribbon diagram, see :func:`double_rail`. Like
    any :class:`~discopy.monoidal.Colour` it fills the region between the two
    wires on either side of it; it also carries the ``width`` of the ribbon,
    i.e. how far apart its two rails are drawn. Taking the adjoint of a
    doubled type swaps the sides of each object, so the two rails stay one
    colour region when their order is reversed.

    Parameters:
        name : The colour filling the inside of the ribbon, ``"gray"`` by
            default with the back of a twisting ribbon filled dark gray.
        label : An optional label for the drawing legend.
        width : The gap between the two rails, defaults to the
            ``ribbon_width`` in :data:`~discopy.config.DRAWING_DEFAULT`.

    Example
    -------
    >>> assert Ribbon() == Ribbon("gray", width=0.25)
    """
    name: str = "gray"
    width: float | None = None

    def __post_init__(self):
        super().__post_init__()
        if self.width is None:
            object.__setattr__(
                self, "width", config.DRAWING_DEFAULT["ribbon_width"])

    def __repr__(self):
        label = "" if self.label is None else f", label={self.label!r}"
        return factory_name(type(self))\
            + f"({self.name!r}{label}, width={self.width})"

    def to_tree(self):
        return dict(super().to_tree(), width=self.width)

    @classmethod
    def from_tree(cls, tree):
        return cls(tree['name'], label=tree.get('label'),
                   width=tree['width'])


def double_rail(
        typ: monoidal.Ty, width: float | None = None, colour="gray"
) -> monoidal.Ty:
    """
    Doubles every object of a type into the two rails of a ribbon, i.e. two
    copies of the object with a shared :class:`Ribbon` as the colour region
    between them, carrying the colour and the width of the ribbon.

    Parameters:
        typ : The type to double.
        width : The gap between the two rails, defaults to the ``ribbon_width``
            in :data:`~discopy.config.DRAWING_DEFAULT`.
        colour : The name of the colour filling the inside of each ribbon,
            or a function from object to colour name.
    """
    rails = []
    for ob in typ.inside:
        left, right = copy(ob), copy(ob)
        left.cod = right.dom = Ribbon(
            colour(ob) if callable(colour) else colour, width=width)
        rails += [left, right]
    return type(typ)(*rails)


@factory
class Ty(braided.Ty):
    """
    A balanced type: applied to a function, a term of this module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(braided.Nat, Ty):
    """
    A natural number ``n`` seen as a balanced type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


@factory
class Diagram(braided.Diagram, BalancedCategory):
    """
    A balanced diagram is a braided diagram with :class:`Twist`, see
    :mod:`~discopy.feedback.balanced` for the traced ones.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    twist_naturality = BalancedCategory.twist_naturality.failing(
        messages.FREE_TWIST)

    ob = Ty

    @classmethod
    def twist(cls, dom: monoidal.Ty) -> Diagram:
        """
        The twist on an object.

        Parameters:
            dom : The domain of the twist.

        Note
        ----
        This calls :attr:`twist_factory`.
        """
        if len(dom) == 0:
            return cls.id(dom)
        return cls.braid(dom[0], dom[1:])\
            >> cls.twist(dom[1:]) @ cls.twist_factory(dom[0])\
            >> cls.braid(dom[1:], dom[0])

    def to_braided(self, width: float | None = None, colour="gray"):
        """
        The dual rail encoding of a diagram, see :class:`DualRail`: it doubles
        every object and sends the twist to its two rails crossing twice. It
        lands in balanced :class:`Diagram`, as the dual rail of a ribbon
        diagram lands in ribbon diagrams.

        Parameters:
            width : The width of a ribbon, i.e. the gap between the two wires
                encoding each object, defaults to the ``ribbon_width`` in
                :data:`~discopy.config.DRAWING_DEFAULT`. Set to ``0`` to return
                the diagram as is, i.e. without doubling it into dual rails.
            colour : The name of the colour filling the inside of each ribbon
                (or a function from object to colour name), passed on to
                :func:`double_rail`.

        Example
        -------

        >>> x = Ty('x')
        >>> braided_twist = Diagram.twist(x).to_braided()

        >>> Equation(Twist(x), braided_twist, symbol='$\\\\mapsto$').draw(
        ...     wire_labels=False,
        ...     doctest="docs/_static/balanced/twist_dual_rail.svg")

        .. image:: /_static/balanced/twist_dual_rail.svg
        """
        width = config.DRAWING_DEFAULT["ribbon_width"]\
            if width is None else width
        return self if not width\
            else self.dual_rail_factory(width, colour)(self)

    def rewrite_to(self, other: Diagram, left=False) -> rewrite.Rewrite:
        """
        The rewrite of one step from the diagram to ``other``: an
        :class:`Untwist` when ``other`` is the diagram without a twist and
        its inverse, or a braided rewrite, see
        :meth:`~discopy.braided.Diagram.rewrite_to`.

        Parameters:
            other : The diagram to rewrite into.
            left : Passed to :meth:`~discopy.braided.Diagram.rewrite_to`.

        Example
        -------
        >>> x = Ty('x')
        >>> diagram = Twist(x) >> Twist(x)[::-1]
        >>> print(diagram.rewrite_to(Id(x)))
        Untwist(x)
        """
        if len(self) == len(other) + 2 and all(
                len(layer.boxes) == 1 for layer in self.inside):
            i = next((i for i, (layer, that) in enumerate(
                zip(self.inside, other.inside)) if layer != that),
                len(other))
            for j in (i, i - 1):
                if not 0 <= j <= len(self) - 2:
                    continue
                try:
                    step = Untwist.at(self, j)
                except AxiomError:
                    continue
                if step.cod == other:
                    return step
        return super().rewrite_to(other, left)


class Box(braided.Box, Diagram):
    """
    A balanced box is a braided box in a balanced diagram.

    Parameters:
        name (str) : The name of the box.
        dom (monoidal.Ty) : The domain of the box, i.e. its input.
        cod (monoidal.Ty) : The codomain of the box, i.e. its output.
    """


class BraidWord(braided.BraidWord, Box):
    """
    A braid word in a balanced diagram.

    >>> x, y = Ty('x'), Ty('y')
    >>> assert BraidWord(x @ y, [1, -1]) == Id(x @ y)
    """


class Braid(braided.Braid, Box):
    """
    Braid in a balanced category.
    """


class DualRailBraid(Box):
    """
    The crossing of two ribbons in the dual rail encoding of a swap.

    Unlike the braid of the doubled types (which decomposes into four wire
    crossings via the hexagon equation), this box is drawn as the two ribbons
    crossing as a whole. It is only used by :meth:`Diagram.to_braided`.

    Parameters:
        left : The ribbon (doubled type) on the top left and bottom right.
        right : The ribbon on the top right and bottom left.
        is_dagger (bool) : Which ribbon goes over the other.
    """
    serialised_attrs = ("left", "right", "is_dagger")

    def __init__(self, left: monoidal.Ty, right: monoidal.Ty, is_dagger=False):
        self.left, self.right = left, right
        name = type(self).__name__ + f"({left}, {right})"
        Box.__init__(
            self, name, left @ right, right @ left,
            is_dagger=is_dagger, draw_as_dual_rail_braid=True)

    def __getnewargs__(self):
        """ The arguments of the constructor, which a pickle reads.
        """
        return self.left, self.right, self.is_dagger

    def __repr__(self):
        str_is_dagger = ", is_dagger=True" if self.is_dagger else ""
        return factory_name(type(self))\
            + f"({self.left!r}, {self.right!r}{str_is_dagger})"

    def dagger(self):
        return type(self)(self.right, self.left, not self.is_dagger)

    def to_tree(self) -> dict:
        """
        Serialise a dual rail braid, keeping which ribbon goes over.

        >>> from discopy.utils import dumps, loads
        >>> x, y = Ty('x'), Ty('y')
        >>> braid = DualRailBraid(x @ x, y @ y)
        >>> assert loads(dumps(braid)) == braid
        >>> assert loads(dumps(braid.dagger())) == braid.dagger()
        """
        tree = {
            'factory': factory_name(type(self)),
            'left': self.left.to_tree(), 'right': self.right.to_tree()}
        if self.is_dagger:
            tree['is_dagger'] = True
        return tree

    @classmethod
    def from_tree(cls, tree: dict) -> DualRailBraid:
        left, right = map(from_tree, (tree['left'], tree['right']))
        return cls(left, right, is_dagger=tree.get('is_dagger', False))


class DualRailTwist(Box):
    """
    The twist of a ribbon in the dual rail encoding, i.e. its two rails
    crossing each other twice. It is only used by :meth:`Diagram.to_braided`.

    Parameters:
        dom : The ribbon (doubled type) being twisted.
        is_dagger (bool) : Which way the rails twist.
    """
    serialised_attrs = ("dom", "is_dagger")

    def __init__(self, dom: monoidal.Ty, is_dagger=False):
        name = type(self).__name__ + f"({dom})"
        Box.__init__(
            self, name, dom, dom,
            is_dagger=is_dagger, draw_as_dual_rail_twist=True)

    def __getnewargs__(self):
        """ The arguments of the constructor, which a pickle reads.
        """
        return self.dom, self.is_dagger

    def __repr__(self):
        str_is_dagger = ", is_dagger=True" if self.is_dagger else ""
        return factory_name(type(self)) + f"({self.dom!r}{str_is_dagger})"

    def dagger(self):
        return type(self)(self.dom, not self.is_dagger)

    @classmethod
    def from_tree(cls, tree: dict) -> DualRailTwist:
        """
        Decode a dual rail twist, which the inherited :meth:`to_tree` writes
        with the ribbon it twists as both its domain and its codomain.

        >>> from discopy.utils import dumps, loads
        >>> twist = DualRailTwist(Ty('x') @ Ty('x'))
        >>> assert loads(dumps(twist)) == twist
        >>> assert loads(dumps(twist.dagger())) == twist.dagger()
        """
        return cls(
            from_tree(tree['dom']), is_dagger=tree.get('is_dagger', False))


class Twist(Box):
    """
    The twist on atomic type :code:`dom`.

    Parameters:
        dom : the domain of the twist.
        is_dagger (bool) : Whether this is the inverse twist.

    Important
    ---------
    :class:`Twist` is only defined for atomic types (i.e. of length 1).
    For complex types, use :meth:`Diagram.twist` instead.
    """
    serialised_attrs = ("dom", "is_dagger")
    drawing_name = "Twist"

    def __init__(self, dom: monoidal.Ty, is_dagger=False):
        assert_isatomic(dom, monoidal.Ty)
        name = type(self).__name__ + f"({dom})"
        Box.__init__(self, name, dom, dom, is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return factory_name(type(self)) + f"({self.dom!r})"

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the twist of an atomic type, or its inverse.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        from hypothesis import strategies as st

        return st.builds(cls, cls.atomic_strategy(types), st.booleans())

    def dagger(self):
        return type(self)(self.dom, not self.is_dagger)

    def __getnewargs__(self):
        """ The arguments of the constructor, which a pickle reads.
        """
        return self.dom, self.is_dagger

    def to_tree(self) -> dict:
        """
        Serialise a twist by its type, keeping whether it is an inverse.

        >>> from discopy.utils import dumps, loads
        >>> x = Ty('x')
        >>> assert loads(dumps(Twist(x).dagger())) == Twist(x).dagger()
        """
        tree = {'factory': factory_name(type(self)), 'dom': self.dom.to_tree()}
        if self.is_dagger:
            tree['is_dagger'] = True
        return tree

    @classmethod
    def from_tree(cls, tree: dict) -> Twist:
        return cls(from_tree(tree['dom']), tree.get('is_dagger', False))


class Sum(braided.Sum, Box):
    """
    A balanced sum is a braided sum and a balanced box.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.
    """


class Functor(braided.Functor):
    """
    A balanced functor is a braided functor that twists.

    Parameters:
        ob_map (Mapping[monoidal.Ty, monoidal.Ty]) :
            Map from :class:`monoidal.Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) :
            The codomain, :code:`Diagram` by default.
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Twist) and not other.is_dagger\
                and hasattr(self.cod, "twist"):
            return self.cod.twist(self(other.dom))
        return super().__call__(other)


class DualRail(Functor):
    """
    The functor sending a balanced diagram to its dual rail encoding, i.e.
    doubling every object into the two rails of a ribbon, every generator into
    a box on the rails of its ribbons and every :class:`Twist` and
    :class:`Braid` into a single box crossing the two ribbons of a wire as a
    whole. It lands in balanced :class:`Diagram`, as
    :class:`~discopy.ribbon.DualRail` lands in ribbon diagrams.

    Parameters:
        width : The gap between the two rails of each ribbon, defaults to the
            ``ribbon_width`` in :data:`~discopy.config.DRAWING_DEFAULT`.
        colour : The name of the colour filling the inside of each ribbon (or
            a function from object to colour name), see :func:`double_rail`.

    Note
    ----
    A dual rail encoding is not determined by its maps: it sends a twist or a
    braid, and at the levels above a swap, a cup or a cap, to a box rather
    than to the same structure on the encoded wires. So it composes with no
    functor but the identity, see :meth:`~discopy.cat.Functor.then`: apply the
    two in turn instead.

    >>> x = Ty('x')
    >>> D, E = DualRail(), DualRail(colour="red")
    >>> D >> E
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: balanced.DualRail composes with no functor...
    >>> assert len(E(D(x))) == 4 and D >> Functor.id(Diagram) is D

    See also
    --------
    :meth:`Diagram.to_braided`
    """
    cod = Diagram
    composes = False
    dual_rail_twist_factory = DualRailTwist
    dual_rail_braid_factory = DualRailBraid

    def __init__(self, width: float | None = None, colour="gray"):
        self.width = config.DRAWING_DEFAULT["ribbon_width"]\
            if width is None else width
        self.colour = colour
        super().__init__(
            ob_map=lambda x: double_rail(x, self.width, self.colour),
            ar_map=lambda f: self.cod.box_factory(
                f.name, self(f.dom), self(f.cod)))

    def __call__(self, other):
        if isinstance(other, Twist):
            return self.dual_rail_twist_factory(
                self(other.dom), other.is_dagger)
        if isinstance(other, Braid):
            return self.dual_rail_braid_factory(
                self(other.left), self(other.right), other.is_dagger)
        return super().__call__(other)


Diagram.box_factory = Box
Diagram.functor_factory = Functor
CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Diagram.braid_factory = Braid
Diagram.braid_word_factory = BraidWord
Diagram.twist_factory = Twist
Diagram.sum_factory = Sum
Diagram.dual_rail_factory = DualRail
Rewrite = rewrite.Rewrite[Diagram]


class Untwist[category](rewrite.Step):
    """
    A twist followed by its inverse cancelled into parallel wires, a step of
    the rewrites of the ``category``, that of ``x`` when not given.

    Parameters:
        x : The type of the wire.
        inverse : Whether the inverse twist comes first.
        is_dagger : Whether the step goes the other way, from the wire to the
            twists.

    Example
    -------
    >>> x = Ty('x')
    >>> step = Untwist(x)
    >>> print(step.dom, "|", step.cod)
    Twist(x) >> Twist(x)[::-1] | Id(x)
    >>> print(Untwist(x, inverse=True).dom)
    Twist(x)[::-1] >> Twist(x)
    >>> assert step.frame(0) == step.dom.to_drawing()
    >>> assert step.frame(1) == step.cod.to_drawing()
    >>> assert step.dagger().dagger() == step
    """
    serialised_attrs = ("x", "*", "inverse", "is_dagger")

    @classmethod
    def subscript_bases(cls, category) -> tuple[type, ...]:
        """ The steps of the category, of which an untwist is one. """
        return (rewrite.Step[category], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of ``x``, or balanced diagrams by default. """
        x = args[0] if args else kwargs.get("x")
        return rewrite.Step.diagram_of(x, Diagram)

    def __init__(self, x: Ty, *, inverse=False, is_dagger=False):
        self.x, self.inverse = x, inverse
        twist = self.category.twist(x)
        twists = twist[::-1] >> twist if inverse else twist >> twist[::-1]
        wire = self.category.id(x)
        rewrite.Step.__init__(
            self, f"Untwist({x}" + (", inverse=True)" if inverse else ")"),
            *((wire, twists) if is_dagger else (twists, wire)),
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"balanced.Untwist({self.x!r}"\
            + (", inverse=True)" if self.inverse else ")")

    def dagger(self) -> Untwist:
        return type(self)(self.x, inverse=self.inverse,
                          is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        The twists shrink into the wire: each strand and each twist box moves
        in a straight line to the bottom of its wire while the height goes to
        zero, as for :meth:`~discopy.braided.Unbraid.frame`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        twists, wire = self.dom.to_drawing(), self.cod.to_drawing()
        if t == 0:
            return twists
        if t == 1:
            return wire
        drawing = twists.relabel_nodes()
        drawing.add_box_corners()
        strands = Graph()
        strands.add_nodes_from(
            node for node in drawing.nodes if node.kind != "box"
            and not node.kind.startswith("box-corner-"))
        for source, target_node in drawing.edges:
            if source.kind != "box" and target_node.kind != "box":
                strands.add_edge(source, target_node)
        for node in drawing.box_nodes:
            if node.box.is_crossing:
                strands.add_edges_from(Backend.crossing_wires(node))
            elif len(node.box.dom) == 1 == len(node.box.cod):
                dom_port = next(drawing.graph.predecessors(node))
                cod_port = next(drawing.graph.successors(node))
                strands.add_edge(dom_port, cod_port)
        target = {}
        for node in drawing.dom_nodes:
            x = wire.positions[node].x
            for other in node_connected_component(strands, node):
                target[other] = Point(x, 0)
        for node in drawing.box_nodes:
            ports = [target[port] for port in drawing.graph.predecessors(node)]
            target[node] = Point(
                sum(p.x for p in ports) / len(ports), 0)
        for node in drawing.nodes:
            if node.kind.startswith("box-corner-"):
                target[node] = target[drawing.box_nodes[node.j]]
        result = drawing.relabel_nodes(positions={
            node: between(p, target[node], t)
            for node, p in drawing.positions.items()}).resized(
                twists, wire, t)
        result.height = (1 - t) * twists.height
        return result

    @classmethod
    def at(cls, diagram: Diagram, i: int) -> rewrite.Rewrite:
        """
        The untwist of the twist at layer ``i`` and its inverse at layer
        ``i + 1`` of a diagram with one box in each layer, whiskered by the
        rest.

        Parameters:
            diagram : The diagram to rewrite.
            i : The layer of the first twist.

        Raises:
            AxiomError : When the two layers are not a twist and its inverse.

        Example
        -------
        >>> x, y = Ty('x'), Ty('y')
        >>> diagram = y @ Twist(x) >> y @ Twist(x)[::-1]
        >>> print(Untwist.at(diagram, 0))
        y @ Untwist(x)
        >>> Untwist.at(Twist(x) >> Twist(x), 0)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Layers 0 and 1 are not a twist and its \
inverse.
        """
        factory_ = cls if cls.category is not None else cls[diagram.factory]
        if i + 1 < len(diagram) and all(
                len(diagram.inside[j].boxes) == 1 for j in (i, i + 1)):
            first, second = diagram.boxes[i:i + 2]
            if isinstance(first, Twist) and first[::-1] == second\
                    and diagram.offsets[i] == diagram.offsets[i + 1]:
                step = factory_(first.dom, inverse=first.is_dagger)
                offset, wires = diagram.offsets[i], diagram.inside[i].dom
                outside = wires[:offset], wires[offset + 1:]
                return step.whisker(diagram[:i], diagram[i + 2:], *outside)
        raise AxiomError(messages.NOT_A_TWIST_PAIR.format(i, i + 1))


Id = Diagram.id


class Equation(braided.Equation):
    """ The :class:`braided.Equation` of balanced diagrams. """


TermBase, Variable, Constant, Application, Kappa = kappa_calculus(
    Diagram)
Term = Variable | Constant | Application | Kappa


Bubble = Box.from_args
