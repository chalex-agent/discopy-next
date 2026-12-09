"""
Peirce's alpha graphs: propositions as diagrams on the unit type, with two
colours of region, the page :data:`white` and the inside of an odd number of
cuts :data:`black`, see :cite:t:`BonchiEtAl24`.

A white region is :class:`~discopy.tensor.Tensor` of ``bool`` as it is: a box
is a relation, composition is ∃ over the middle wire and tensor is ∧. A black
region is the same structure conjugated by elementwise negation ¬: a black
box ``R`` is ¬R, black composition is the relative sum and black tensor is
∨. A :class:`Cut` is where the colour changes: the diagram inside it is the
:meth:`Diagram.negative` of the one outside, i.e. the same with its colours
swapped, so that the complement ``~d`` is the cut of the negative of ``d``,
with the boundary of ``d``.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Diagram
    Box
    Cut
    Functor
    Model
    Inference
    DoubleCut
    Erase
    Insert
    Iterate

The connectives and :class:`~discopy.peirce.formula.Formula` are those of
:mod:`~discopy.peirce.formula`, imported here.

Example
-------
>>> p, q = Box("p"), Box("q")
>>> M = Model(ar={"p": True, "q": False})
>>> assert M(p & q) == M(p) @ M(q) and not M(p & q).array.any()
>>> assert M(p | q).array.all() and not M(~p).array.any()

The double cut is the identity in every model:

>>> from itertools import product
>>> for P, Q in product((False, True), repeat=2):
...     M = Model(ar={"p": P, "q": Q})
...     assert M(~~(p & ~q)) == M(p & ~q)

An implication is Peirce's scroll: the formula ``p <= q`` is compiled to
``p`` beside the cut of ``q``, all inside a cut, see
:meth:`~discopy.peirce.formula.Formula.to_diagram`, which reads back as the
formula ``~(p & ~q)`` with :meth:`Diagram.to_formula`, equal in every model:

>>> from discopy.peirce.formula import Prop
>>> implication = Prop("p") <= Prop("q")
>>> scroll = implication.to_diagram()
>>> assert scroll == ~(p @ ~q)
>>> print(scroll.to_formula())
~(p & ~q)
>>> for P, Q in product((False, True), repeat=2):
...     M = Model(ar={"p": P, "q": Q})
...     assert implication.eval(M) == M(scroll) == scroll.to_formula().eval(M)
>>> scroll.draw(doctest="docs/_static/peirce/scroll.svg")

.. image:: /_static/peirce/scroll.svg
    :align: center

Proofs
------
Peirce's rules of inference are steps of :data:`Rewrite`, see
:class:`Inference`: the :class:`DoubleCut`, the :class:`Erase` of a graph in
the white region, the :class:`Insert` of one in the black and the
:class:`Iterate` of a graph into a cut beside it. Each step goes from a
diagram to one it entails in every model, its region read as the model reads
it. Modus ponens, ``p & (p <= q)`` entails ``q``, deiterates ``p`` out of the
scroll, eliminates the double cut around ``q`` and erases ``p``:

>>> proof = Iterate(p, ~q, is_dagger=True)\\
...     >> DoubleCut(q).whisker(left=p) >> Erase(p).whisker(right=q)
>>> print(proof.dom.to_formula(), "|", proof.cod.to_formula())
p & ~(p & ~q) | q
>>> for layer in proof.inside: print(layer.dom.to_formula())
p & ~(p & ~q)
p & ~~q
p & q
>>> for P, Q in product((False, True), repeat=2):
...     M = Model(ar={"p": P, "q": Q})
...     for layer in proof.inside:
...         assert M(layer.dom).array <= M(layer.cod).array
>>> _ = proof.to_gif(
...     timestep=800, doctest="docs/_static/peirce/modus-ponens.gif")

.. image:: /_static/peirce/modus-ponens.gif
    :align: center

A step happens inside a cut as it does outside, see
:meth:`~discopy.rewrite.Rewrite.bubble`, and the complement of a step is the
cut of its negative, the other way round:

>>> inside = DoubleCut(q.negative()).whisker(left=p.negative()).bubble()
>>> print(inside.dom.to_formula(), "|", inside.cod.to_formula())
~(p & ~~q) | ~(p & q)
>>> print((~Iterate(p, q)).dom.to_formula())
~(p & ~(p & q))
"""

from __future__ import annotations

import operator
from copy import copy
from typing import Callable, Self

import numpy

from discopy import closed, monoidal, rewrite
from discopy.matrix import Array
from discopy.monoidal import Colour
from discopy.drawing import Drawing
from discopy.tensor import Dim, Tensor
from discopy.testable import Equation, Inequation, axiom
from discopy.utils import (
    export, AxiomError, category, classproperty, factory_name)

white, black = Colour("white"), Colour("black")
""" The colours of the two regions, the page and the inside of a cut. """

NEGATIVE = {white: black, black: white}
""" The other colour of each region, which a cut changes to. """


def negative_wire(wire: monoidal.Wire) -> monoidal.Wire:
    """
    The wire with the colour on each side swapped, all else kept.

    >>> wire = monoidal.Wire("x", dom=white, cod=white)
    >>> assert negative_wire(wire).dom == black == negative_wire(wire).cod
    """
    result = copy(wire)
    dom, cod = wire.dom, wire.cod
    result.dom, result.cod = NEGATIVE[dom], NEGATIVE[cod]  # ty: ignore
    return result


class Region:
    """
    The colours of the regions as the sort a law quantifies over, drawn as
    the :data:`white` page, the :data:`black` region being reached through
    cuts: an independent draw of each object of a law would mix colours.

    >>> from hypothesis import find
    >>> assert find(Region.strategy(), lambda _: True) == white
    """
    @staticmethod
    def strategy():
        """ Generate the colour of the page. """
        from hypothesis import strategies as st

        return st.just(white)


@category
class Ty(monoidal.Ty):
    """
    An alpha type is the empty type of a region, :data:`white` by default: a
    proposition has no wires.

    >>> assert Ty() == Ty.id(white) and Ty.id(black).dom == black
    >>> Ty("x")
    Traceback (most recent call last):
    ...
    TypeError: An alpha type is the empty type of a region, got ('x',).
    """
    def __init__(self, *inside, dom=None, cod=None, **params):
        inside = tuple(params.pop("inside", inside))
        if inside:
            raise TypeError(
                f"An alpha type is the empty type of a region, got {inside}.")
        dom = white if dom is None else dom
        super().__init__(dom=dom, cod=dom if cod is None else cod, **params)

    Box = None
    """ No wire is named, so there is no canonical instance of a law, see
    :meth:`~discopy.testable.Axiom.canonical`. """

    @classmethod
    def typeparams(cls) -> tuple[type, type]:
        """
        The objects of alpha types as a category are the colours of their
        regions, see :class:`Region`, but for its natural numbers, which
        have none.

        >>> assert Ty.typeparams() == (Region, Ty)
        """
        if issubclass(cls, monoidal.Nat):
            return monoidal.Ty.typeparams.__func__(cls)
        return Region, cls

    @classmethod
    def strategy(cls, dom=None, cod=None):
        """
        Generate the empty type of the page, or of the region ``dom`` or
        ``cod`` when given: one draw of a law shares its objects, so a law
        quantifies over the white region, the black one inside its cuts.

        >>> from hypothesis import find
        >>> assert find(Ty.strategy(dom=black), lambda _: True) == Ty.id(black)
        """
        from hypothesis import strategies as st

        return st.just(cls.id(dom or cod or white))


@category
class Diagram(monoidal.Diagram):
    """
    An alpha diagram is a monoidal diagram on regions coloured :data:`white`
    or :data:`black`, the dunders its connectives: ``&`` and ``|`` are ∧ and
    ∨ in either region, the tensor ∧ in the white one and ∨ in the black.

    >>> p, q = Box("p"), Box("q")
    >>> assert p & q == p @ q and p | q == ~(~p & ~q)
    >>> assert (~p).colour == p.colour == white and (~p).arg.colour == black
    >>> P, Q = p.negative(), q.negative()
    >>> assert P | Q == P @ Q and P & Q == ~(~P | ~Q)
    """
    ob = Ty

    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None, **params):
        """
        Generate the boxes of a region and their cuts, nested at most twice.

        >>> from hypothesis import find
        >>> cut = find(Diagram.generator_strategy(), lambda f: f.boxes[0].args)
        >>> assert cut.colour == white and cut.boxes[0].arg.colour == black
        """
        from hypothesis import strategies as st

        return st.recursive(
            super().generator_strategy(dom=dom, cod=cod, **params),
            lambda inner: inner.map(operator.invert), max_leaves=3)

    @property
    def colour(self) -> Colour:
        """
        The colour of the region around the diagram.

        >>> assert Box("p").colour == white and (~Box("p")).arg.colour == black
        """
        return self.dom.dom

    @classmethod
    def negative_functor(cls) -> Functor:
        """
        The functor that swaps the colours of every region, from ``cls`` to
        itself, the category of diagrams ``cls`` is a box of.

        >>> F = Diagram.negative_functor()
        >>> assert F(Ty()) == Ty.id(black) and F(F(Box("p"))) == Box("p")
        """
        diagram = cls.ar

        def ob_map(typ):
            return typ.ar(*map(negative_wire, typ.inside))

        def ar_map(box):
            return box.rebuild(dom=functor(box.dom), cod=functor(box.cod))
        functor = diagram.Functor(
            ob_map, ar_map, dom=diagram, cod=diagram, colour_map=NEGATIVE)
        return functor

    def negative(self) -> Diagram:
        """
        The photographic negative: the same diagram with the colour of every
        region swapped, which denotes its complement.

        >>> p = Box("p")
        >>> assert p.negative().colour == black
        >>> assert p.negative().negative() == p
        """
        return self.negative_functor()(self)

    def bubble(self, *args, **params) -> Cut:
        """
        The :class:`Cut` of a diagram, the bubble of this category.

        >>> p = Box("p").negative()
        >>> assert p.bubble() == Cut(p) == ~Box("p")
        """
        return self.Cut(self, *args, **params)

    def __invert__(self):
        """
        The complement ``~d``, the cut of the :meth:`negative` of ``d`` with
        the boundary of ``d``.

        >>> p = Box("p")
        >>> assert ~p == Cut(p.negative()) and (~p).colour == white
        """
        return self.negative().bubble(dom=self.dom, cod=self.cod)

    def conjunction(self, other: Diagram) -> Diagram:
        """
        The juxtaposition of two diagrams in their region, their tensor: ∧ in
        the white region and ∨ in the black one.

        >>> p, q = Box("p"), Box("q")
        >>> assert p.conjunction(q) == p @ q
        """
        return self @ other

    def __and__(self, other: Diagram) -> Diagram:
        """
        The conjunction, :meth:`conjunction` in the white region and
        ``~(~d | ~e)`` in the black one, so that a model reads it as ∧ in
        either.

        >>> p, q = Box("p").negative(), Box("q").negative()
        >>> M = Model(ar={"p": False, "q": True})
        >>> assert M(p & q) == M(p) @ M(q) and M(p).array.all()
        """
        if self.colour == black:
            return ~(~self | ~other)
        return self.conjunction(other)

    def __or__(self, other: Diagram) -> Diagram:
        """
        The disjunction, :meth:`conjunction` in the black region and
        ``~(~d & ~e)`` in the white one, so that a model reads it as ∨ in
        either.

        >>> p, q = Box("p"), Box("q")
        >>> M = Model(ar={"p": True, "q": True})
        >>> assert M(p | q).array.all()
        >>> assert not M(p.negative() | q.negative()).array.any()
        """
        if self.colour == black:
            return self.conjunction(other)
        return ~(~self & ~other)

    def relative_sum(self, other: Diagram) -> Diagram:
        """
        The relative sum, ∀ over the middle wire: ``~(~d >> ~e)`` in the
        white region, and the composition of the black one.

        >>> P, Q = Box("p").negative(), Box("q").negative()
        >>> assert P.relative_sum(Q) == P >> Q
        """
        if self.colour == black:
            return self >> other
        return ~(~self >> ~other)

    def par(self, other: Diagram) -> Diagram:
        """
        The product ∨ of two relations: ``~(~d @ ~e)`` in the white region,
        and the tensor of the black one.

        >>> P, Q = Box("p").negative(), Box("q").negative()
        >>> assert P.par(Q) == P @ Q
        """
        if self.colour == black:
            return self @ other
        return ~(~self @ ~other)

    @classmethod
    def blank(cls, dom: Ty, cod: Ty) -> Diagram:
        """
        The blank graph of a region from ``dom`` to ``cod``, with no box:
        true in the white region and false in the black, see :class:`Erase`
        and :class:`Insert`. An alpha type has no wire, so it is the
        identity.

        Parameters:
            dom : The domain.
            cod : The codomain, equal to the domain.

        >>> assert Diagram.blank(Ty(), Ty()) == Id(Ty())
        >>> assert not Model()(Diagram.blank(*2 * (Ty.id(black), ))).array
        """
        if dom != cod:
            raise AxiomError(f"An alpha type has no wire, got {dom}, {cod}.")
        return cls.id(dom)

    def double_cut(self) -> rewrite.Rewrite | None:
        """
        The elimination of the first double cut of a diagram, the outermost
        first, as a rewrite of one :class:`DoubleCut`, ``None`` when there
        is none, see :meth:`eliminate_double_cuts`.

        >>> p, q = Box("p"), Box("q")
        >>> print(p.double_cut(), "|", (p @ ~~q).double_cut())
        None | p >> DoubleCut(q)
        """
        for i, layer in enumerate(self.inside):
            for k, box in enumerate(layer.boxes_or_types):
                found = box.double_cut() if isinstance(box, Cut) else None
                if found is None:
                    continue
                hole = found.inside[0].context
                inside = layer.boxes_or_types
                context = self[:i] >> self.ar(
                    (type(layer)(*inside[:k], hole, *inside[k + 1:]), ),
                    layer.dom, layer.cod) >> self[i + 1:]
                result = self.Rewrite.Layer(context)
                return self.Rewrite((result, ), result.dom, result.cod)
        return None

    def eliminate_double_cuts(self) -> rewrite.Rewrite:
        """
        The rewrite that eliminates every double cut of a diagram, the
        outermost first, each with a :class:`DoubleCut`: a proof that it is
        equivalent to its codomain, with no double cut.

        >>> p, q = Box("p"), Box("q")
        >>> proof = (~~(p @ ~~~~q)).eliminate_double_cuts()
        >>> for layer in proof.inside: print(layer)
        DoubleCut(p >> ~~~~q)
        p >> DoubleCut(~~q)
        p >> DoubleCut(q)
        >>> assert proof.cod == p @ q
        """
        result = self.Rewrite.id(self)
        while (step := result.cod.double_cut()) is not None:
            result = result >> step
        return result

    def to_formula(self) -> Formula:
        """
        The formula of a diagram, see :meth:`Formula.from_diagram`, which a
        model reads as the diagram, see :meth:`Formula.to_diagram`.

        >>> p, q = Box("p"), Box("q")
        >>> print((p @ ~q).to_formula(), (~(p @ ~q)).to_formula())
        p & ~q ~(p & ~q)
        """
        return self.formula.from_diagram(self)

    # Peirce's rules of inference, each the law of an :class:`Inference`.
    @axiom
    def double_negation(cls, d: Self) -> Equation[Self]:
        """ Two cuts with nothing between them vanish, see :class:`DoubleCut`.
        """
        return cls.Equation(~~d, d)

    @axiom
    def erasure(cls, d: Self) -> Inequation[Self]:
        """ A graph in the white region entails the blank graph, see
        :class:`Erase`. """
        if d.colour != white:
            raise AxiomError(
                "Erase in the white region, insert in the black.")
        return Inequation(d, d.blank(d.dom, d.cod))

    @axiom
    def insertion(cls, d: Self) -> Inequation[Self]:
        """ The blank graph entails any graph in the black region, see
        :class:`Insert`. """
        if d.colour != black:
            raise AxiomError(
                "Insert in the black region, erase in the white.")
        return Inequation(d.blank(d.dom, d.cod), d)

    @axiom
    def iteration(cls, d: Self, e: Self) -> Equation[Self]:
        """ A graph beside a cut may be copied into it, see :class:`Iterate`.
        """
        return cls.Equation(
            d.conjunction(~e), d.conjunction(~d.conjunction(e)))

    @axiom
    def idempotence(cls, d: Self) -> Equation[Self]:
        """ A graph may be copied in its own area, see :class:`Iterate`. """
        return cls.Equation(d, d.conjunction(d))


for law in ("double_negation", "erasure", "insertion", "iteration",
            "idempotence"):
    setattr(Diagram, law, getattr(Diagram, law).failing(
        "a free diagram is no model: the law holds in every model, "
        "see beta.Model"))

for law in ("hypergraph_identity", "hypergraph_composition",
            "hypergraph_tensor", "hypergraph_section", "map_agreement"):
    setattr(Diagram, law, getattr(Diagram, law).inapplicable(
        "a hypergraph or a map is symmetric, it would lose the colour of "
        "a region"))


@Diagram.extend
class Box(monoidal.Box, Diagram):
    """
    An alpha box is a proposition, a box on the unit type of its region,
    :data:`white` by default.

    >>> assert Box("p").dom == Box("p").cod == Diagram.ob.id(white)
    """
    def __init__(self, name: str, dom=None, cod=None, **params):
        dom = self.ob.id(white) if dom is None else dom
        cod = dom if cod is None else cod
        super().__init__(name, dom, cod, **params)


@Diagram.factory
class Cut(Box):
    """
    A cut is a bubble around a diagram of the other colour, its boundary the
    :meth:`Diagram.negative` of that of the diagram by default. The cut of a
    diagram denotes its complement, which commutes with the converse, so the
    dagger of a cut is the cut of the dagger.

    >>> p = Box("p").negative()
    >>> assert Cut(p).colour == white and Cut(p).arg.colour == black
    >>> assert Cut(p).dagger() == Cut(p.dagger())
    >>> print(Cut(p), Cut(Cut(p).negative()))
    ~p ~~p
    >>> Cut(Box("p"), dom=Box("p").dom)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: A cut changes the colour of its region, \
got white inside white.
    """
    serialised_attrs = classproperty(lambda cls: ("arg", ) + tuple(
        attr for attr in cls.ar.Box.serialised_attrs
        if attr not in ("*", "args", "method", "is_dagger")))

    def __init__(self, arg: Diagram, dom=None, cod=None, name="", **params):
        negative = arg.negative_functor()
        dom = negative(arg.dom) if dom is None else dom
        cod = negative(arg.cod) if cod is None else cod
        if arg.colour in (dom.dom, cod.dom):
            raise AxiomError(
                "A cut changes the colour of its region, "
                f"got {arg.colour.name} inside {dom.dom.name}.")
        if params.pop("method", "bubble") != "bubble":
            raise ValueError("A cut is a bubble, its method is 'bubble'.")
        if params.pop("is_dagger", False):
            raise ValueError(
                "A cut commutes with the dagger: take the cut of the dagger.")
        super().__init__(name, dom, cod, args=(arg, ), **params)

    @property
    def is_complement(self) -> bool:
        """
        Whether the cut is the complement ``~d`` of a diagram ``d``, i.e. it
        has the boundary of ``d``, no name and no data.

        >>> assert (~Box("p")).is_complement
        >>> assert not Cut(Box("p").negative(), name="c").is_complement
        """
        negative = self.negative_functor()
        return (self.dom, self.cod) == tuple(map(negative, (
            self.arg.dom, self.arg.cod))) and not self.name\
            and self.data is None and not getattr(self, "z", 0)

    def rebuild(self, **changes) -> Cut:
        """
        The cut with some fields changed, its one arg given as ``arg`` or as
        the ``args`` of a bubble.

        >>> p, q = Box("p").negative(), Box("q").negative()
        >>> assert Cut(p).rebuild(args=(q, )) == Cut(q)
        """
        if "args" in changes:
            changes["arg"], = changes.pop("args")
        return super().rebuild(**changes)

    def double_cut(self) -> rewrite.Rewrite | None:
        """
        The elimination of this double cut, else of the first double cut
        inside it, see :meth:`Diagram.double_cut`, drawn inside this cut.

        >>> p = Box("p")
        >>> print((~p).double_cut(), "|", (~~p).double_cut())
        None | DoubleCut(p)
        >>> print((~~~p).double_cut(), "|", (~(p @ ~~p)).double_cut())
        DoubleCut(~p) | ~(p >> DoubleCut(p))
        >>> named = Cut((p @ ~~p).negative(), name="c")
        >>> assert named.double_cut().cod == Cut((p @ p).negative(), name="c")
        """
        inner = self.arg
        box = inner.boxes[0] if len(inner.boxes) == 1 else None
        if isinstance(box, Cut) and box == inner and box.is_complement\
                and DoubleCut(box.arg).dom == self:
            return DoubleCut(box.arg)
        found = inner.double_cut()
        fields = {attr: getattr(self, attr)
                  for attr in ("dom", "cod", "name", "data")}
        return None if found is None else found.bubble(**fields)

    def dagger(self) -> Cut:
        """
        The cut of the dagger of the arg, as complement and converse commute.

        >>> p = Box("p").negative()
        >>> assert Cut(p).dagger() == Cut(p.dagger()) and not Cut(p).is_dagger
        """
        return self.rebuild(
            arg=self.arg.dagger(), dom=self.cod, cod=self.dom)

    def __str__(self):
        if not self.is_complement:
            return super().__str__()
        inside = str(self.arg.negative())
        return "~" + (inside if " " not in inside else f"({inside})")

    def atoms(self) -> list:
        """
        The atoms of the diagram the cut prints the complement of, those of
        its arg in the other colour, when it is a complement.

        >>> p = Box("p")
        >>> assert (~p).atoms() == p.atoms()
        """
        if not self.is_complement:
            return super().atoms()
        return self.arg.negative().atoms()


class Inference[category](rewrite.Law):
    """
    An inference of Peirce's, a step of the rewrites of the ``category`` of
    its diagram, an alpha or a beta :class:`Diagram`.

    An inference is sound in the region of its diagrams: ``M(r.dom) <=
    M(r.cod)`` in every :class:`Model` ``M``, which reads a black diagram as
    the complement of its image, e.g. the blank black region as false. Every
    context is monotone in that reading, a cut too, since ``M(Cut(d)) ==
    M(d)``: a rewrite inside a cut, see
    :meth:`~discopy.rewrite.Rewrite.bubble`, is as sound as it is outside.
    Each one is the instance of a law of :class:`Diagram`, see
    :class:`~discopy.rewrite.Law`, which :class:`~discopy.peirce.beta.Model`
    checks. It is the :meth:`negative` that reverses an inference, so that the
    complement ``~r`` of an inference ``r`` from ``d`` to ``e`` goes from
    ``~e`` to ``~d``, the cut of its negative.

    >>> p = Box("p")
    >>> step = ~Erase(p)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    ~Insert(p) | ~Top | ~p
    >>> assert not Model(ar={"p": False})(step.dom).array
    """
    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which an inference is one.

        >>> assert Inference.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the diagram, the first argument. """
        return (args[0] if args else kwargs["diagram"]).ar

    def negative(self) -> Inference:
        """
        The inference on the negatives of its diagrams, the other way round.

        >>> p = Box("p")
        >>> assert Erase(p).negative() == Insert(p.negative())
        """
        raise NotImplementedError

    def __invert__(self) -> rewrite.Rewrite:
        return self.negative().bubble()

    def frame(self, t: float) -> Drawing:
        """
        The drawing of the domain for the first half of the way and of the
        codomain for the second, the two graphs being no isotopy apart.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        >>> step = DoubleCut(Box("p"))
        >>> assert step.frame(.4) == step.dom.to_drawing()
        >>> assert step.frame(.5) == step.cod.to_drawing()
        """
        return (self.dom if t < .5 else self.cod).to_drawing()


class DoubleCut(Inference):
    """
    The elimination of a double cut, from ``~~d`` to ``d``, or its
    introduction when ``is_dagger``: an equivalence in either region, on a
    diagram with any boundary.

    Parameters:
        diagram : The diagram ``d`` inside the double cut.
        is_dagger : Whether to introduce the double cut instead.

    >>> p = Box("p")
    >>> step = DoubleCut(p)
    >>> print(step, "|", step.dom, "|", step.cod)
    DoubleCut(p) | ~~p | p
    >>> assert step.dagger() == DoubleCut(p, is_dagger=True)
    >>> assert step.negative() == DoubleCut(p.negative()).dagger()
    """
    serialised_attrs = ("diagram", "*", "is_dagger")

    def __init__(self, diagram: Diagram, *, is_dagger=False):
        self.diagram = diagram
        rewrite.Law.__init__(
            self, diagram.ar.double_negation, diagram, is_dagger=is_dagger,
            name=f"DoubleCut({diagram})")

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> DoubleCut:
        return type(self)(self.diagram, is_dagger=not self.is_dagger)

    def negative(self) -> DoubleCut:
        return type(self)(
            self.diagram.negative(), is_dagger=not self.is_dagger)


class Erase(Inference):
    """
    The erasure of a diagram in the white region, to the blank graph with
    its boundary, see :meth:`Diagram.blank`: sound since the blank graph is
    true, and whiskered it erases one of two graphs side by side.

    Parameters:
        diagram : The diagram to erase, in the white region.

    >>> p, q = Box("p"), Box("q")
    >>> step = Erase(q).whisker(left=p)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    p >> Erase(q) | p & q | p
    >>> Erase(p.negative())
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Erase in the white region, insert in the black.
    """
    serialised_attrs = ("diagram", )

    def __init__(self, diagram: Diagram):
        self.diagram = diagram
        rewrite.Law.__init__(
            self, diagram.ar.erasure, diagram, name=f"Erase({diagram})")

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r})"

    def dagger(self):
        """ None: an erasure has no converse, see :class:`Insert`. """
        raise AxiomError("An erasure has no converse, see Insert.")

    def negative(self) -> Insert:
        return Insert(self.diagram.negative())


class Insert(Inference):
    """
    The insertion of a diagram in the black region, from the blank graph
    with its boundary, see :meth:`Diagram.blank`: sound since the blank
    black graph is false, the negative of an :class:`Erase`.

    Parameters:
        diagram : The diagram to insert, in the black region.

    >>> p, q = Box("p"), Box("q")
    >>> step = ~Erase(q)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    ~Insert(q) | ~Top | ~q
    >>> Insert(p)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Insert in the black region, erase in the white.
    """
    serialised_attrs = ("diagram", )

    def __init__(self, diagram: Diagram):
        self.diagram = diagram
        rewrite.Law.__init__(
            self, diagram.ar.insertion, diagram,
            name=f"Insert({diagram.negative()})")

    def __repr__(self):
        return factory_name(type(self)) + f"({self.diagram!r})"

    def dagger(self):
        """ None: an insertion has no converse, see :class:`Erase`. """
        raise AxiomError("An insertion has no converse, see Erase.")

    def negative(self) -> Erase:
        return Erase(self.diagram.negative())


class Iterate(Inference):
    """
    The iteration of a diagram ``d`` into the cut ``~e`` beside it, from
    ``d & ~e`` to ``d & ~(d & e)``, or into its own area, from ``d`` to
    ``d & d``, when there is no ``target``, or its deiteration when
    ``is_dagger``: an equivalence in either region, ``&`` being the
    juxtaposition of the region, see :meth:`Diagram.conjunction`. Deeper cuts
    are reached by iterating again from the copy, then deiterating it.

    Parameters:
        diagram : The diagram ``d`` to iterate.
        target : The diagram ``e`` whose complement it is iterated into, if
            any.
        is_dagger : Whether to deiterate instead.

    >>> p, q = Box("p"), Box("q")
    >>> step = Iterate(p, q)
    >>> print(step, "|", step.dom.to_formula(), "|", step.cod.to_formula())
    Iterate(p, q) | p & ~q | p & ~(p & q)
    >>> assert step.negative() == Iterate(
    ...     p.negative(), q.negative(), is_dagger=True)
    >>> print(step.caption, step.dagger().caption)
    Iterate Deiterate
    >>> print(Iterate(~p).cod.to_formula())
    ~p & ~p
    """
    serialised_attrs = ("diagram", "target", "*", "is_dagger")

    def __init__(self, diagram: Diagram, target: Diagram | None = None, *,
                 is_dagger=False):
        self.diagram, self.target = diagram, target
        law, args = (diagram.ar.idempotence, (diagram, )) if target is None\
            else (diagram.ar.iteration, (diagram, target))
        rewrite.Law.__init__(
            self, law, *args, is_dagger=is_dagger,
            name="Iterate(" + ", ".join(map(str, args)) + ")")

    def __repr__(self):
        target = "" if self.target is None else f", {self.target!r}"
        return factory_name(type(self)) + f"({self.diagram!r}{target}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    @property
    def caption(self) -> str:
        """ Deiterate when reversed, else Iterate. """
        return "Deiterate" if self.is_dagger else "Iterate"

    def dagger(self) -> Iterate:
        return type(self)(
            self.diagram, self.target, is_dagger=not self.is_dagger)

    def negative(self) -> Iterate:
        target = None if self.target is None else self.target.negative()
        return type(self)(
            self.diagram.negative(), target, is_dagger=not self.is_dagger)


@Diagram.extend
class Functor(monoidal.Functor):
    """
    An alpha functor is a monoidal functor that sends a :class:`Cut` to the
    cut of its image, or to its elementwise negation in a category of
    arrays, e.g. :class:`~discopy.tensor.Tensor` of ``bool``.

    >>> F = Model(ar={"p": True}).functor()
    >>> assert not F(~Box("p")).array.any()
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Cut) and issubclass(self.cod, Array):
            result = self(other.arg).map(operator.not_, dtype=bool)
            for _ in range(abs(getattr(other, "z", 0))):
                result = result.r if other.z > 0 else result.l
            return result
        return super().__call__(other)


class Model:
    """
    A model sends each wire to a finite set, by its name, and each box to a
    relation, its truth values as a Boolean array: a box and its
    :meth:`Diagram.negative` share their name, and so their relation.

    The image of a diagram is that of the functor :meth:`functor` gives,
    which forgets the colours and negates each cut, negated once more when
    the diagram is in the black region: a black box ``R`` is ¬R.

    Parameters:
        ob : The size of the set of each wire, by name.
        ar : The truth values of each box, by name.

    >>> p = Box("p")
    >>> M = Model(ar={"p": True})
    >>> assert M(p).array.all() and not M(p.negative()).array.any()
    >>> from discopy import peirce
    >>> assert eval(repr(M)) == M
    """
    def __init__(self, ob: dict | None = None, ar: dict | None = None):
        self.ob, self.ar = dict(ob or {}), dict(ar or {})

    def __eq__(self, other):
        """
        Two models are equal when they send each name to the same size and
        the same truth values, in whatever order they were given.

        >>> assert Model(ar={"p": 1, "q": 0}) == Model(ar={"q": 0, "p": 1})
        >>> assert Model(ar={"p": [1]}) == Model(ar={"p": 1})
        """
        def values(mapping):
            return sorted(
                (key, numpy.asarray(value).reshape(-1).tolist())
                for key, value in mapping.items())
        return type(self) is type(other) and all(
            values(getattr(self, attr)) == values(getattr(other, attr))
            for attr in ("ob", "ar"))

    __hash__ = None

    def __repr__(self):
        return f"{factory_name(type(self))}(ob={self.ob!r}, ar={self.ar!r})"

    diagram: type[Diagram]
    """ The category of diagrams the model interprets, by default. """

    def functor(self, dom: type[Diagram] | None = None) -> monoidal.Functor:
        """
        The functor from a category of diagrams ``dom`` into
        :class:`~discopy.tensor.Tensor` of ``bool`` this model gives, which
        forgets the colour of the region around a diagram.

        >>> M = Model(ar={"p": True})
        >>> assert M.functor()(Box("p").negative()).array.all()
        """
        dom = self.diagram if dom is None else dom

        def ob_map(typ):
            return Dim(*(self.dim(wire.name) for wire in typ.inside))

        def ar_map(box):
            return Tensor[bool](self.array(box), *map(
                functor, (box.dom, box.cod)))

        functor = dom.Functor(
            ob_map, ar_map, dom=dom, cod=Tensor[bool],
            colour_map=lambda _: None)
        return functor

    def dim(self, name: str) -> int:
        """
        The size of the set of a wire, by name: 2 for ``"Prop"``, the truth
        values, else the one given in :attr:`ob`, and ``n ** m`` for the
        name ``"(X >> Y)"`` of the functions from a set of size ``m`` to one
        of size ``n``, e.g. the subsets of ``X`` for ``"(X >> Prop)"``, see
        :meth:`Formula.to_diagram`.

        >>> M = Model(ob={"X": 3})
        >>> assert M.dim("X") == 3 and M.dim("((X >> Prop) >> Prop)") == 256
        """
        if name == "Prop":
            return 2
        if name in self.ob:
            return self.ob[name]
        depth = 0
        for i, char in enumerate(name):
            depth += {"(": 1, ")": -1}.get(char, 0)
            if depth == 1 and name.startswith(" >> ", i):
                exponent, base = name[1:i], name[i + 4:-1]
                return self.dim(base) ** self.dim(exponent)
        raise KeyError(name)

    def tabulate(self, typ: closed.markov.Ty, function: Callable) -> int:
        """
        The value of a function of a sort ``typ = T >> U``, given as a
        Python ``function`` on the values of ``T``: the number written
        ``function(0) function(1) ...`` in base the size of ``U``, see
        :meth:`apply`.

        >>> M = Model(ob={"X": 3})
        >>> X = Sort("X")
        >>> assert M.tabulate(X >> Prop, lambda a: a != 1) == 0b101
        """
        size, base = (self.dim(str(t)) for t in (typ.exponent, typ.base))
        return sum(function(a) * base ** (size - 1 - a) for a in range(size))

    def apply(self, value: int, argument: int, typ: closed.markov.Ty) -> int:
        """
        The value of a function of a sort ``typ = T >> U`` on an argument,
        the digit of its value at that argument, see :meth:`tabulate`.

        >>> M = Model(ob={"X": 3})
        >>> X = Sort("X")
        >>> assert [M.apply(5, a, X >> Prop) for a in range(3)] == [1, 0, 1]
        """
        size, base = (self.dim(str(t)) for t in (typ.exponent, typ.base))
        return value // base ** (size - 1 - argument) % base

    def array(self, box: Diagram) -> list | numpy.ndarray:
        """
        The truth values of a box, by name: the one given in :attr:`ar`,
        else that of the box ``Ev`` from ``(X >> Y) @ X`` to ``Y``, which
        evaluates a function, and of ``In`` from ``(X >> Prop) @ X`` to the
        unit, which is membership, see :meth:`Formula.to_diagram`.

        >>> from discopy.peirce import beta
        >>> F, x = beta.Ty("(X >> Prop)"), beta.Ty("X")
        >>> In = beta.Box("In", F @ x, beta.unit)
        >>> M = Model(ob={"X": 2})
        >>> numpy.asarray(M.array(In)).astype(int).tolist()
        [[0, 0], [0, 1], [1, 0], [1, 1]]
        """
        if box.name in self.ar:
            return self.ar[box.name]
        if box.name not in ("Ev", "In"):
            raise KeyError(box.name)
        function, *argument = (self.dim(w.name) for w in box.dom.inside)
        base = self.dim(box.cod.inside[0].name) if box.cod.inside else 2
        size = argument[0] if argument else 1
        digits = numpy.array([[
            f // base ** (size - 1 - a) % base for a in range(size)]
            for f in range(function)])
        if box.name == "In":
            return digits.reshape(function, *argument) == 1
        return digits[:, :, None] == numpy.arange(base)

    def __call__(self, diagram: Diagram) -> Tensor:
        if diagram.colour not in NEGATIVE:
            raise ValueError(
                f"A region is white or black, got {diagram.colour}.")
        result = self.functor(diagram.ar)(diagram)
        return result if diagram.colour == white\
            else result.map(operator.not_, dtype=bool)


Model.diagram = Diagram
Id = Diagram.id
Rewrite = rewrite.Rewrite[Diagram]

# pylint: disable-next=wrong-import-position,unused-import  # re-exported
from discopy.peirce.formula import (  # noqa: E402,F401  # re-exported
    Sort, Formula, Prop, Top, Bottom, Not, And, Or, Implies, Iff)

Diagram.formula = Formula

export(__name__)
