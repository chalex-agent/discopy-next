# -*- coding: utf-8 -*-

"""
The free symmetric category, i.e. diagrams with swaps.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Permutation
    Layer
    Diagram
    Box
    Swap
    Slide
    Sum
    Functor
    DualRail
    Equation
    TermBase
    Variable
    Constant
    Application
    Kappa
    Let
    Sampler

Terms
-----

A symmetric diagram with exactly one output reads as a term of the linear
kappa calculus, see :class:`TermBase`: a swap is the order of the variables,
and the term evaluates back to the diagram up to the axioms below.

>>> x, y = Ty('x'), Ty('y')
>>> diagram = Swap(x, y) >> Box('f', y @ x, x)
>>> print(diagram.to_term())
(x @ y)(lambda x0, x1: f(x1, x0))
>>> assert Equation(diagram.to_term().eval(), diagram)

Axioms
------

>>> x, y, z, w = map(Ty, "xyzw")
>>> f, g = Box("f", x, y), Box("g", z, w)

Triangle
========

>>> assert Diagram.swap(Ty(), x) == Id(x) == Diagram.swap(x, Ty())

Hexagon
=======

>>> assert Diagram.swap(x, y @ z) == Swap(x, y) @ z >> y @ Swap(x, z)
>>> assert Diagram.swap(x @ y, z) == x @ Swap(y, z) >> Swap(x, z) @ y
>>> Equation(Diagram.swap(x, y @ z), Diagram.swap(x @ y, z), symbol='').draw(
...     space=2, doctest='docs/_static/symmetric/hexagons.svg', figsize=(5, 2))

.. image:: /_static/symmetric/hexagons.svg
    :align: center

Involution
==========
a.k.a. Reidemeister move 2

>>> assert Swap(x, y)[::-1] == Swap(y, x)
>>> assert Equation(Swap(x, y) >> Swap(y, x), Id(x @ y))
>>> Equation(Swap(x, y) >> Swap(y, x), Id(x @ y)).draw(
...     doctest='docs/_static/symmetric/inverse.svg', figsize=(3, 2))

.. image:: /_static/symmetric/inverse.svg
    :align: center

Naturality
==========

>>> naturality = Equation(
...     f @ g >> Swap(f.cod, g.cod), Swap(f.dom, g.dom) >> g @ f)
>>> assert naturality
>>> naturality.draw(
...     doctest='docs/_static/symmetric/naturality.svg', figsize=(3, 2))

.. image:: /_static/symmetric/naturality.svg
    :align: center

Yang-Baxter
===========
a.k.a. Reidemeister move 3

This is a special case of naturality.

>>> yang_baxter_left = Swap(x, y) @ z >> y @ Swap(x, z) >> Swap(y, z) @ x
>>> yang_baxter_right = x @ Swap(y, z) >> Swap(x, z) @ y >> z @ Swap(x, y)
>>> assert Equation(yang_baxter_left, yang_baxter_right)

Both sides foliate to the same single permutation.

>>> yang_baxter_middle = yang_baxter_left.foliation()
>>> assert yang_baxter_middle == yang_baxter_right.foliation()
>>> assert yang_baxter_middle == Permutation(x @ y @ z, [2, 1, 0])
>>> Equation(yang_baxter_left, yang_baxter_middle, yang_baxter_right).draw(
...     doctest='docs/_static/symmetric/yang-baxter.svg', figsize=(5, 2))

.. image:: /_static/symmetric/yang-baxter.svg
    :align: center

"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import ClassVar, Self

from discopy import (
    cat, monoidal, balanced, hypergraph, cmap, messages, rewrite)
from discopy.abc import (
    BalancedCategory, ClosedMonoidalCategory, ClosedSymmetricCategory,
    CompactCategory,
    DaggerMonoidalCategory, PivotalCategory, RigidCategory, SpacialCategory,
    SymmetricCategory)
from discopy.testable import (
    FUEL, Axiom, Equation as AbstractEquation, Rule, axiom)
from discopy.cat import factory, Structural
from discopy.monoidal import (  # noqa: F401  pylint: disable=unused-import
    Wire, let)
from discopy.python import finset
from discopy.utils import (
    export,
    AxiomError, BinaryBoxConstructor, assert_iscomposable, assert_isinstance,
    classproperty, factory_key, factory_name, from_tree)


class Layer(monoidal.Layer):
    """
    A tensor product of generators and non-empty plumbing, where plumbing is a
    type when it is the identity and a :class:`Permutation` otherwise.
    :class:`Swap` is the permutation ``[1, 0]`` on two atomic wires.

    Plumbing components are coalesced, so a permutation given between two
    types becomes one permutation. Generators can be consecutive. An
    identity permutation is stored as its type, hence a layer with a single
    permutation always permutes: the identity is the empty diagram, not a
    layer.

    A layer with no crossing is stored exactly as a
    :class:`~discopy.monoidal.Layer`.

    Parameters:
        inside : Generators and plumbing, with at least one generator or one
                 non-identity permutation.

    Examples
    --------
    >>> x, y = Ty('x'), Ty('y')
    >>> f, perm = Box('f', x, y), Permutation(x @ y, [1, 0])
    >>> assert Layer(x, f, y).boxes_or_types == (x, f, y)
    >>> assert Layer(x, f, perm).boxes_or_types == (x, f, perm)
    >>> assert Layer(x, perm, y) == Layer(Permutation(x @ x @ y @ y,
    ...     [0, 2, 1, 3]))

    Forgetting the distinction between plumbing and generators, a
    permutation is one more box of the layer: :attr:`boxes`,
    :attr:`boxes_and_offsets` and the rewrites indexed by them count it as
    one.

    >>> assert Layer(x, f, perm).boxes_and_offsets == [(f, 1), (perm, 2)]
    """


@factory
class Diagram(balanced.Diagram, SymmetricCategory):
    """
    A symmetric diagram is a balanced diagram with :class:`Swap` boxes.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (monoidal.Ty) : The domain of the diagram, i.e. its input.
        cod (monoidal.Ty) : The codomain of the diagram, i.e. its output.

    Note
    ----
    Equality and hashing of symmetric diagrams is always syntactic: two
    diagrams are equal if and only if they are built from the same layers.
    To compare diagrams up to hypergraph isomorphism (swaps, spider fusion,
    trace plumbing) use ``from discopy.symmetric import Equation``, i.e. the
    :class:`Equation` whose :attr:`~Equation.up_to` is :attr:`to_hypergraph`.

    >>> x, y = Ty("x"), Ty("y")
    >>> a = Swap(x, y) >> Swap(y, x)
    >>> assert a != Id(x @ y)
    >>> assert Equation(a, Id(x @ y))

    Note
    ----
    Symmetric diagrams can be defined using the standard syntax for functions.

    >>> x = Ty('x')
    >>> f = Box('f', x @ x, x)
    >>> g = Box('g', x, x @ x)

    >>> @Diagram.from_callable(x @ x @ x, x @ x @ x)
    ... def diagram(x0, x1, x2):
    ...     x3 = f(x2, x0)
    ...     x4, x5 = g(x1)
    ...     return x5, x3, x4
    >>> diagram.draw(wire_labels=False,
    ...              doctest='docs/_static/symmetric/decorator.svg')

    .. image:: /_static/symmetric/decorator.svg
        :align: center

    Every variable must be used exactly once or this will raise an error.

    >>> from pytest import raises
    >>> from discopy.utils import AxiomError

    >>> with raises(AxiomError) as err:
    ...     Diagram.from_callable(x, x @ x)(lambda x: (x, x))
    >>> print(err.value)
    symmetric.Diagram has no cups or caps for the wiring of this map.

    >>> with raises(AxiomError) as err:
    ...     Diagram.from_callable(x, Ty())(lambda x: ())
    >>> print(err.value)
    symmetric.Diagram has no cups or caps for the wiring of this map.

    Note
    ----
    The swaps of atomic types are generated by :attr:`Swap`, which every
    subclass decorated with :func:`factory` builds as its own subclass of
    :class:`Swap`. It is the braid of a symmetric category, i.e.
    :attr:`braided.Diagram.Braid` reads it:

    >>> @factory
    ... class Shuffle(Diagram): ...
    >>> assert issubclass(Shuffle.Swap, Swap)
    >>> assert issubclass(Shuffle.Swap, Shuffle)
    >>> assert Shuffle.Braid is Shuffle.Swap
    """
    # A hypergraph is faithful from symmetric categories on.
    bifunctoriality = SymmetricCategory.bifunctoriality
    disjoint_interchange = monoidal.Diagram.disjoint_interchange.inapplicable(
        messages.SYMMETRIC_INTERCHANGE)
    dagger_monoidality = DaggerMonoidalCategory.dagger_monoidality
    dagger_monoidality_symmetric = DaggerMonoidalCategory.dagger_monoidality\
        .weaken(within=SymmetricCategory)
    braid_naturality = SymmetricCategory.braid_naturality
    braid_then_inverse = SymmetricCategory.braid_then_inverse
    inverse_then_braid = SymmetricCategory.inverse_then_braid
    inverse_braiding = SymmetricCategory.inverse_braiding
    twist_naturality = BalancedCategory.twist_naturality

    Box: ClassVar[type["balanced.Box"]]
    Functor: ClassVar[type["Functor"]]
    Swap: ClassVar[type["Swap"]]
    Permutation: ClassVar[type["Permutation"]]
    Sum: ClassVar[type["balanced.Sum"]]
    Braid = classproperty(lambda cls: cls.Swap)
    Plumbing = None
    Layer = Layer
    Twist = classmethod(lambda cls, dom: cls.id(dom))

    @classmethod
    def Equation(cls, *terms: Diagram) -> AbstractEquation:
        """
        The equation of a law, compared up to the isomorphism of the
        hypergraphs of its terms, the coherence theorem of symmetric
        categories: sliding boxes past each other and composing swaps is
        absorbed, while a free trace, curry or feedback is a box of the
        hypergraph like any other.

        >>> x = Ty('x')
        >>> f, g = Box('f', Ty(), x), Box('g', x, Ty())
        >>> assert Diagram.Equation(f @ g, g >> f)
        """
        return Equation(*terms)

    @classmethod
    def strategy(  # pylint: disable=arguments-differ,too-many-arguments
            # terminal strategy: declares its own keyword-only bounds
            cls, *, dom=None, cod=None, fuel=FUEL, within=None,
            locations=False):
        """
        Draw a diagram by one of two ways: :meth:`search`, the derivation from
        the rules of the category, or :meth:`quotient_strategy`, the downgrade
        of its combinatorial representation, which draws larger diagrams in
        one go.
        A morphism premise of the search is drawn by this strategy in turn,
        so a derived diagram can contain a sampled one. A search ``within``
        the rules of a weaker structure is not mixed with the sample, which
        has all the structure of the category.

        Parameters are those of :meth:`search`, but ``locations``, which
        raises :class:`NotImplementedError` when true, see
        :meth:`~discopy.monoidal.Box.strategy`.

        >>> from hypothesis import find
        >>> x = Ty('x')
        >>> diagram = find(Diagram.strategy(dom=x, cod=x),
        ...                lambda d: len(d.boxes) > 1)
        >>> assert (diagram.dom, diagram.cod) == (x, x)
        """
        from hypothesis import strategies as st

        if locations:
            raise NotImplementedError(messages.SYMMETRIC_INTERCHANGE)
        derivations = cls.search(dom=dom, cod=cod, fuel=fuel, within=within)
        if within is not None:
            return derivations
        return st.one_of(derivations, cls.quotient_strategy(
            dom=dom, cod=cod, fuel=fuel))

    @classmethod
    def quotient_strategy(cls, *, dom=None, cod=None, fuel=FUEL):
        """
        Sample symmetric diagrams through their quotient: a combinatorial map
        drawn by :meth:`~discopy.cmap.CMap.strategy` with at most ``fuel + 1``
        boxes, monogamous unless the category has cups and caps, downgraded
        with :meth:`~discopy.cmap.CMap.to_diagram`, which makes its cycles
        explicit as traces and its crossings as swaps.
        """
        return cmap.CMap[cls].strategy(  # ty: ignore[invalid-type-form]
            dom=dom, cod=cod, max_leaves=fuel + 1).map(
                lambda graph: graph.to_diagram())

    @classmethod
    def swap(cls, left: monoidal.Ty, right: monoidal.Ty) -> Diagram:
        """
        The diagram that swaps the ``left`` and ``right`` wires.

        Parameters:
            left : The type at the top left and bottom right.
            right : The type at the top right and bottom left.

        Note
        ----
        This calls :func:`balanced.hexagon` and :attr:`Swap`.
        """
        return cls.braid(left, right)  # ty: ignore[invalid-return-type]

    @classmethod
    def permutation(
            cls, xs: Sequence[int],
            doms: Sequence[monoidal.Ty] | monoidal.Nat | None = None
    ) -> Diagram:
        """
        The diagram that permutes the types in ``doms``, one block each: a
        native :class:`Permutation` of their wires when the category has
        one, see :meth:`from_permutation`, a composition of swaps otherwise,
        see :meth:`Permutation.to_swaps`.

        Parameters:
            xs : A permutation, as a sequence of integers or a
                 :class:`finset.Permutation`.
            doms : A sequence of types of the same length as :code:`xs`,
                   default is :code:`Nat(len(xs))`.

        Example
        -------
        >>> x, y, z = Ty('x'), Ty('y'), Ty('z')
        >>> assert Diagram.permutation([1, 0], [x @ y, z])\\
        ...     == Permutation(x @ y @ z, [2, 0, 1])
        >>> assert Diagram.permutation([0, 1], [x @ y, z]) == Id(x @ y @ z)
        """

        types = cls.ob.Nat(len(xs)) if doms is None else doms
        size = len(types)
        nat = types if isinstance(types, monoidal.Nat)\
            else next(iter(types), None)
        unit = type(nat)() if isinstance(nat, monoidal.Nat)\
            else cls.ob() if nat is None else nat.id(nat.dom)
        tensor = lambda tys: unit.tensor(*tys)
        dom = tensor(types)

        xs = finset.Permutation(xs, size)
        if xs.is_identity:
            return cls.id(dom)
        if cls.Permutation.ar is cls:
            sizes = [1] * size if isinstance(types, monoidal.Nat)\
                else [len(typ) for typ in types]
            return cls.Permutation(dom, finset.Permutation(
                finset.Function.permutation(xs, sizes)).dagger())
        return cls.swaps(xs, types)

    @classmethod
    def swaps(
            cls, xs: Sequence[int],
            doms: Sequence[monoidal.Ty] | monoidal.Nat | None = None
    ) -> Diagram:
        """
        The composition of swaps that permutes the types in ``doms``, one
        block each, see :meth:`permutation`.

        Parameters:
            xs : A permutation, as a sequence of integers or a
                 :class:`finset.Permutation`.
            doms : A sequence of types of the same length as :code:`xs`,
                   default is :code:`Nat(len(xs))`.

        Example
        -------
        >>> x, y, z = Ty('x'), Ty('y'), Ty('z')
        >>> assert Equation(Diagram.swaps([1, 2, 0], [x, y, z]),
        ...                 Permutation(x @ y @ z, [1, 2, 0]))
        """
        types = cls.ob.Nat(len(xs)) if doms is None else doms
        size = len(types)
        nat = types if isinstance(types, monoidal.Nat)\
            else next(iter(types), None)
        unit = type(nat)() if isinstance(nat, monoidal.Nat)\
            else cls.ob() if nat is None else nat.id(nat.dom)
        tensor = lambda tys: unit.tensor(*tys)
        xs = finset.Permutation(xs, size)
        if xs.is_identity:
            return cls.id(tensor(types))
        i = xs[0]
        left, head, right = (
            types[slice]
            for slice in (
                slice(0, i), i, slice(i + 1, None)
            )
        )
        rest = (left @ right if isinstance(types, monoidal.Ty)
                else left + right)  # ty: ignore[unsupported-operator]
        return cls.swap(
            tensor(left), head  # ty: ignore[invalid-argument-type]
        ) @ tensor(right) >> head @ cls.swaps(
            [x - 1 if x > i else x for x in xs[1:]], rest)

    @classmethod
    def from_permutation(
            cls, perm: Sequence[int], dom: monoidal.Ty | None = None
    ) -> Diagram:
        """
        The :meth:`permutation` of the wires of ``dom``, one block each.

        Parameters:
            perm : A permutation, as a sequence of integers or a
                   :class:`finset.Permutation`.
            dom : A type of the same length as :code:`perm`,
                  default is :code:`Nat(len(perm))`.

        Examples
        --------
        >>> x, y, z = Ty('x'), Ty('y'), Ty('z')
        >>> assert Diagram.from_permutation([1, 2, 0], x @ y @ z)\\
        ...     == Permutation(x @ y @ z, [1, 2, 0])
        """
        dom = cls.ob.Nat(len(perm)) if dom is None else dom
        perm = finset.Permutation(perm, len(dom))
        if perm.is_identity:
            return cls.id(dom)
        if cls.Permutation.ar is cls:
            return cls.Permutation(dom, perm)
        return cls.permutation(perm, dom)

    def permute(self, *xs: int) -> Diagram:
        """
        Post-compose with a permutation written as the historical swap
        decomposition, i.e. its :meth:`swaps`, one transposition each. Use
        :meth:`permutation` or :meth:`from_permutation` to construct a
        native :class:`Permutation` box.

        Parameters:
            xs : A list of integers representing a permutation.

        Examples
        --------
        >>> x, y, z = Ty('x'), Ty('y'), Ty('z')
        >>> diagram = Id(x @ y @ z).permute(2, 0, 1)
        >>> assert diagram.cod == z @ x @ y
        >>> assert len(diagram) == 2
        """
        return self >> self.swaps(list(xs), self.cod)

    def simplify(self):
        """ Simplify by translating back and forth to hypergraph. """
        return self.to_hypergraph().to_diagram()

    def depth(self):
        """
        The depth of a symmetric diagram.

        Examples
        --------
        >>> x = Ty('x')
        >>> f = Box('f', x, x)
        >>> assert Id(x).depth() == Id().depth() == 0
        >>> assert f.depth() == (f @ f).depth() == 1
        >>> assert (f @ f >> Swap(x, x)).depth() == 1
        >>> assert (f >> f).depth() == 2 and (f >> f >> f).depth() == 3
        """
        return self.to_hypergraph().depth()

    hypergraph_section = monoidal.Diagram.hypergraph_section


@Diagram.factory(SymmetricCategory.permuting)
class Permutation(Structural, Diagram.Box):
    """
    A permutation box, i.e. a :class:`Box` that reorders its input wires.

    A permutation holds a :class:`~discopy.python.finset.Permutation` ``perm``
    as attribute, with the convention that output wire ``i`` comes from input
    wire ``perm[i]``, i.e. ``cod[i] == dom[perm[i]]``.

    A :class:`Layer` stores it as plumbing rather than as a generator, and the
    identity permutation is the identity diagram. The transposition ``[1, 0]``
    on two atomic wires constructs a :class:`Swap`. Other permutations draw as
    a single band of crossing wires rather than a staircase of swaps.

    Parameters:
        dom : The domain, i.e. the wires to permute.
        perm : The permutation as a :class:`finset.Permutation`, a list or
            any iterable, which is read once into a list unless it is a
            sequence.

    Examples
    --------
    >>> x, y, z, w = map(Ty, "xyzw")
    >>> perm = Permutation(x @ y @ z, [1, 2, 0])
    >>> assert perm.cod == y @ z @ x
    >>> assert perm.dagger() == Permutation(y @ z @ x, [2, 0, 1])
    >>> assert Equation(perm >> perm.dagger(), Id(x @ y @ z))
    >>> assert perm @ Id(w) == Permutation(x @ y @ z @ w, [1, 2, 0, 3])
    >>> assert Permutation(x @ y, [1, 0]) == Swap(x, y)
    >>> assert Permutation(x @ y, [0, 1]) == Id(x @ y)
    >>> assert Permutation(x @ y, iter([1, 0])) == Swap(x, y)

    Writing permutations by hand keeps swap-heavy diagrams compact: a whole
    permutation occupies a single layer rather than a quadratic staircase of
    swaps. Reversing four wires before a single layer of boxes is a
    permutation layer followed by a box layer.

    >>> f0, f1 = Box("f0", w, x), Box("f1", z, y)
    >>> g0, g1 = Box("g0", y, z), Box("g1", x, w)
    >>> reverse = Permutation(x @ y @ z @ w, [3, 2, 1, 0])
    >>> diagram = reverse >> f0 @ f1 @ g0 @ g1
    >>> diagram.depth()
    1
    >>> diagram.draw(
    ...     doctest='docs/_static/symmetric/foliation.svg', figsize=(4, 4))

    .. image:: /_static/symmetric/foliation.svg
        :align: center
    """
    serialised_attrs = ("dom", "perm")

    def __new__(cls, dom: monoidal.Ty | None = None,
                perm: Iterable[int] | None = None):
        listed = finset.Permutation(perm, len(dom))\
            if isinstance(dom, monoidal.Ty) and perm is not None\
            and not isinstance(perm, Sequence | monoidal.Ty) else None
        perm = perm if listed is None else listed
        factory = cls.ar.Swap\
            if dom is not None and cls is not cls.ar.Swap\
            and isinstance(perm, Sequence)\
            and finset.Permutation.is_swap(perm) else cls
        result = super(Permutation, factory).__new__(factory)
        if listed is not None:
            result.perm = listed
        return result

    def __init__(self, dom: monoidal.Ty, perm: Iterable[int]):
        self.perm = finset.Permutation(
            perm if isinstance(perm, Sequence) else self.perm, len(dom))
        cod = dom[:0].tensor(*(dom[i] for i in self.perm))
        name = f"Permutation({list(self.perm)})"
        super().__init__(
            name, dom, cod, drawing_name=name,
            draw_as_wires=True, draw_as_permutation=True,
            permutation_indices=tuple(self.perm))

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate a permutation of two or three atomic types, other than the
        identity, which is no box.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        from hypothesis import strategies as st

        def permutations(dom):
            return st.permutations(range(len(dom))).map(
                lambda perm: cls(dom, perm))

        atoms = st.lists(cls.atomic_strategy(types), min_size=2, max_size=3)
        return atoms.map(lambda xs: xs[0].tensor(*xs[1:])).flatmap(
            permutations).filter(lambda perm: not perm.is_identity)

    @property
    def is_identity(self) -> bool:
        """
        Whether the underlying permutation is the identity.

        >>> assert Permutation(Ty('x', 'y'), [0, 1]).is_identity
        """
        return self.perm.is_identity

    @property
    def size(self) -> int:
        """ Structural permutations are not generator boxes in a layer. """
        return 0

    def setoid(self):
        if self.is_identity:
            return (), self.dom, self.cod
        return factory_key(type(self)), self.dom, tuple(self.perm)

    def to_drawing(self):
        """ Draw as a compact band, or as wires for the identity. """
        from discopy.drawing import Drawing
        return Drawing.id(self.dom) if self.is_identity\
            else Drawing.from_box(self)

    def to_swaps(self) -> Diagram:
        """
        The same permutation built as a composition of swaps.

        >>> x, y, z = Ty('x'), Ty('y'), Ty('z')
        >>> perm = Permutation(x @ y @ z, [1, 2, 0])
        >>> assert Equation(perm.to_swaps(), perm)
        """
        doms = self.dom if isinstance(self.dom, monoidal.Nat)\
            else list(map(self.ob, self.dom.inside))
        return self.ar.swaps(self.perm, doms)

    @property
    def premises(self) -> dict:
        """
        The permutation and the wires it permutes, which the permutation is
        the :attr:`~discopy.abc.SymmetricCategory.permuting` of.

        >>> x, y = Ty('x'), Ty('y')
        >>> perm = Permutation(x @ y @ x, [1, 2, 0])
        >>> assert perm.premises == {"xs": (1, 2, 0), "doms": (x, y, x)}
        >>> assert Equation(perm.rule(**perm.premises), perm)
        """
        doms = (self.ob.Nat(1), ) * len(self.dom)\
            if isinstance(self.dom, monoidal.Nat)\
            else tuple(map(self.ob, self.dom.inside))
        return {"xs": tuple(self.perm), "doms": doms}

    def to_tree(self) -> dict:
        """
        Serialise a permutation, see :func:`~discopy.utils.dumps`.

        >>> from discopy.utils import dumps, loads
        >>> x, y = Ty('x'), Ty('y')
        >>> assert loads(dumps(Permutation(x @ y, [1, 0])))\\
        ...     == Permutation(x @ y, [1, 0])
        """
        return dict(factory=factory_name(type(self)),
                    dom=self.dom.to_tree(), perm=list(self.perm))

    @classmethod
    def from_tree(cls, tree: dict) -> Permutation:
        return cls(from_tree(tree['dom']), tree['perm'])

    def dagger(self) -> Permutation:
        return type(self)(self.cod, self.perm.dagger())

    def fuse(self, other: Permutation) -> Diagram:
        """
        The composite with another permutation as one permutation, i.e. the
        identity diagram when they are inverse.

        Parameters:
            other : The permutation to compose with.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert Swap(x, y).fuse(Swap(y, x)) == Id(x @ y)
        """
        assert_iscomposable(self, other)
        return self.ar.from_permutation(
            [self.perm[i] for i in other.perm], self.dom)

    def tensor(self, *others):
        """
        Tensoring plumbing with plumbing gives one wider permutation: a run
        of permutations and types coalesces into the permutation on the
        disjoint union of their underlying :class:`.finset.Permutation`.

        A generator interrupts the run, from which point the layers are
        those of an ordinary :meth:`.monoidal.Diagram.tensor`.

        >>> x = Ty('x')
        >>> perm = Permutation(x @ x, [1, 0])
        >>> assert perm.tensor(x, perm) == Permutation(
        ...     x ** 5, [1, 0, 2, 4, 3])
        """
        perms, dom, plumbing = [self.perm], self.dom, 0
        while plumbing < len(others) and (
                isinstance(others[plumbing], (Permutation, monoidal.Ty))
                or isinstance(others[plumbing], Diagram)
                and not others[plumbing].inside):
            other, plumbing = others[plumbing], plumbing + 1
            if isinstance(other, Permutation):
                perms.append(other.perm)
                dom = dom @ other.dom
            else:
                typ = other if isinstance(other, monoidal.Ty) else other.dom
                perms.append(finset.Permutation.id(len(typ)))
                dom = dom @ typ
        result = self if len(perms) == 1 else self.Permutation(
            dom, perms[0].tensor(*perms[1:]))
        rest = others[plumbing:]
        return result if not rest\
            else super(Permutation, result).tensor(*rest)

    def __rmatmul__(self, other):
        if not isinstance(other, monoidal.Ty):
            return super().__rmatmul__(other)
        perm = finset.Permutation.id(len(other)).tensor(self.perm)
        return self.Permutation(other @ self.dom, perm)

    def __repr__(self):
        return f"{factory_name(type(self))}({self.dom!r}, {list(self.perm)})"

    def __str__(self):
        return f"Permutation({self.dom}, {list(self.perm)})"


Layer.plumbing = (monoidal.Ty, Permutation)


@Diagram.factory
class Swap(Permutation, balanced.Diagram.Braid, BinaryBoxConstructor,
           Diagram.Box):
    """
    The permutation ``[1, 0]`` of two atomic types.

    Parameters:
        left : The type on the top left and bottom right.
        right : The type on the top right and bottom left.

    Important
    ---------
    :class:`Swap` is only defined for atomic types (i.e. of length 1).
    For complex types, use :meth:`Diagram.swap` instead.
    """
    serialised_attrs = ("left", "right")

    def __setstate__(self, state):
        state.setdefault('perm', finset.Permutation([1, 0], 2))
        super().__setstate__(state)

    def __init__(self, left, right):
        if not isinstance(right, monoidal.Ty) and len(left) == 2:
            perm = finset.Permutation(
                right if isinstance(right, Sequence) else self.perm, 2)
            if not perm.is_swap():
                raise ValueError(messages.NOT_A_SWAP.format(list(perm)))
            left, right = left[:1], left[1:]
        self.perm = finset.Permutation([1, 0], 2)
        balanced.Diagram.Braid.__init__(self, left, right)
        Diagram.Box.__init__(self, self.name, self.dom, self.cod,
                             draw_as_wires=True, draw_as_braid=False)

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the swap of two atomic types.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        from hypothesis import strategies as st

        atoms = cls.atomic_strategy(types)
        return st.builds(cls, atoms, atoms)

    def dagger(self):
        return type(self)(self.right, self.left)

    def to_swaps(self):
        return self

    def to_drawing(self):
        return Diagram.Box.to_drawing(self)

    def __repr__(self):
        return balanced.Diagram.Braid.__repr__(self)

    def __str__(self):
        return self.name


@Diagram.extend
class Functor(balanced.Functor):
    """
    A symmetric functor is a monoidal functor that preserves swaps.

    Parameters:
        ob_map (Mapping[monoidal.Ty, monoidal.Ty]) :
            Map from :class:`monoidal.Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) :
            The codomain, :code:`Diagram` by default.

    Note
    ----
    A :class:`Permutation`, a :class:`Swap` included, is the conclusion of
    the rule :attr:`~discopy.abc.SymmetricCategory.permuting` and is sent to
    that rule in the codomain, on the images of its wires, one block per
    wire, as any generator is, see :meth:`cat.Functor.__call__`: a native
    permutation box when the codomain has one, so that the identity functor
    is the identity and a functor commutes with whiskering on the nose. The
    rule is admissible, i.e. derived from the braid: into a codomain with
    braids and no permutations, a swap is sent to the braid of the images of
    its wires and any other permutation to the image of its swaps, see
    :meth:`Permutation.to_swaps`.

    >>> x, y, z = map(Ty, "xyz")
    >>> perm = Permutation(x @ y @ z, [1, 2, 0])
    >>> assert Functor.id(Diagram)(perm) == perm
    >>> assert Functor.id(Diagram)(Swap(x, y)) == Swap(x, y)
    >>> G = Functor(lambda ob: ob @ ob, lambda box: box)
    >>> assert G(Swap(x, y) @ z) == G(Swap(x, y)) @ G(z)
    >>> bx, by, bz = map(balanced.Ty, "xyz")
    >>> F = Functor({x: bx, y: by, z: bz}, {}, cod=balanced.Diagram)
    >>> print(F(Swap(x, y) @ z))
    Braid(x, y) @ z
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Swap) and not hasattr(self.cod, "permutation")\
                and hasattr(self.cod, "braid"):
            return self.cod.braid(self(other.left), self(other.right))
        if isinstance(other, Permutation) and not isinstance(other, Swap)\
                and not hasattr(self.cod, "permutation"):
            swaps, dom = other.to_swaps(), other.dom
            if len(swaps) != 1:
                return self(swaps)
            i = next(i for i, j in enumerate(other.perm) if i != j)
            swap = other.Swap(dom[i:i + 1], dom[i + 1:i + 2])
            return self(monoidal.Layer(dom[:i], swap, dom[i + 2:]))
        return super().__call__(other)


@Diagram.extend
class DualRail(balanced.DualRail, Functor):
    """
    The functor sending a symmetric diagram to its dual rail encoding, i.e.
    :class:`~discopy.balanced.DualRail` sending a :class:`Permutation` to the
    dual rail braids of its swaps.

    >>> x, y, z = map(Ty, "xyz")
    >>> diagram = (Swap(x, y) @ z).to_braided()
    >>> assert [type(box) for box in diagram.boxes] == [balanced.DualRailBraid]
    """
    def __call__(self, other):
        if isinstance(other, Permutation) and not isinstance(other, Swap):
            return Functor.__call__(self, other)
        return super().__call__(other)


CMap = cmap.CMap[Diagram]

for level in (
        ClosedMonoidalCategory, ClosedSymmetricCategory, RigidCategory,
        PivotalCategory, CompactCategory):
    for name, law in vars(level).items():
        if isinstance(law, (Axiom, Rule)):
            setattr(CMap, name, law.inapplicable(messages.MAP_HAS_NO_ADJOINTS))

Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id


class Slide[category](rewrite.Step):
    """
    A box slides down through a permutation that keeps the wires of its
    codomain together, in order: the naturality of the symmetry, a step of
    the rewrites of the ``category``, that of ``box`` when not given. Under
    the permutation, the box sits where its codomain went, and the
    permutation carries the wires of its domain instead.

    Parameters:
        box : The box that slides.
        perm : The permutation under it.
        i : The wire of ``perm.dom`` where the codomain of ``box`` starts.
        is_dagger : Whether the box slides up instead.

    Example
    -------
    >>> x, y, z = map(Ty, "xyz")
    >>> f = Box('f', x @ x, y)
    >>> step = Slide(f, Permutation(z @ y @ z, [1, 2, 0]), 1)
    >>> print(step.dom)
    z @ f @ z >> Permutation(z @ y @ z, [1, 2, 0])
    >>> print(step.cod)
    Permutation(z @ x @ x @ z, [1, 2, 3, 0]) >> f @ z @ z
    >>> assert step.dagger().dom == step.cod
    >>> g = Box('g', x, y @ y)
    >>> Slide(g, Permutation(y @ y @ z, [0, 2, 1]), 0)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Box g has no permutation ... at wire 0.
    """
    serialised_attrs = ("box", "perm", "i", "*", "is_dagger")

    @classmethod
    def levels(cls, category) -> tuple[type, ...]:
        """
        The steps of the category, of which a slide is one.

        >>> from discopy import rewrite
        >>> assert Slide.levels(Diagram) == (rewrite.Step[Diagram], )
        >>> assert issubclass(Slide[Diagram], rewrite.Step[Diagram])
        """
        return (rewrite.Step[category], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the box that slides, the first argument. """
        return (args[0] if args else kwargs["box"]).ar

    def __init__(self, box: monoidal.Box, perm: Permutation, i: int,
                 is_dagger=False):
        self.box, self.perm, self.i = box, perm, i
        n, k, xs = len(box.cod), len(box.dom), list(perm.perm)
        j = xs.index(i) if i in xs else None
        if not n or j is None or perm.dom[i:i + n] != box.cod\
                or xs[j:j + n] != list(range(i, i + n)):
            raise AxiomError(messages.NO_PERMUTATION_TO_SLIDE.format(
                box, perm, i))
        blocks = [x if x <= i else x - n + 1 for x in xs[:j + 1] + xs[j + n:]]
        dom = perm.dom[:i] @ box @ perm.dom[i + n:] >> perm
        cod = box.ar.from_permutation(
            [b + (k - 1) * (b > i) + t for b in blocks
             for t in range(k if b == i else 1)],
            perm.dom[:i] @ box.dom @ perm.dom[i + n:])\
            >> perm.cod[:j] @ box @ perm.cod[j + n:]
        dom, cod = (cod, dom) if is_dagger else (dom, cod)
        rewrite.Step.__init__(
            self, f"Slide({box}, {perm}, {i})", dom, cod, is_dagger=is_dagger)

    def __repr__(self):
        return f"symmetric.Slide({self.box!r}, {self.perm!r}, {self.i}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> Slide:
        return type(self)(
            self.box, self.perm, self.i, is_dagger=not self.is_dagger)

    def frame(self, t: float):
        """
        The crossings shrink into the box and grow out of its other side,
        see :meth:`~discopy.drawing.Drawing.slide`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        return self.dom.to_drawing().slide(self.cod.to_drawing(), t)

    @classmethod
    def at(cls, diagram: Diagram, k: int) -> rewrite.Rewrite:
        """
        The slide of box ``k`` of a diagram with one box in each layer
        down through the permutation under it, whiskered by the rest.

        Parameters:
            diagram : The diagram to rewrite.
            k : The index of the box to slide.

        Raises:
            AxiomError : When the box under it is not a permutation that
                keeps its codomain together.

        Example
        -------
        >>> x, y = Ty('x'), Ty('y')
        >>> f = Box('f', x, y)
        >>> diagram = f @ y >> Swap(y, y) >> y @ f.dagger()
        >>> print(Slide.at(diagram, 0))
        Slide(f, Swap(y, y), 0) >> y @ f[::-1]
        """
        if any(len(diagram.inside[j].boxes) != 1 for j in (k, k + 1)):
            raise AxiomError(messages.NOT_ONE_BOX.format(k, k + 1, diagram))
        box, perm = diagram.boxes[k], diagram.boxes[k + 1]
        offset, wires = diagram.offsets[k + 1], diagram.inside[k + 1].dom
        if not isinstance(perm, Permutation):
            raise AxiomError(messages.NO_PERMUTATION_TO_SLIDE.format(
                box, perm, diagram.offsets[k] - offset))
        step = cls(box, perm, diagram.offsets[k] - offset)
        return step.whisker(
            diagram[:k], diagram[k + 2:],
            wires[:offset], wires[offset + len(perm.dom):])


class Equation(monoidal.Equation):
    """
    The :class:`monoidal.Equation` of symmetric diagrams compared up to
    hypergraph isomorphism, i.e. up to swaps, spider fusion and trace plumbing.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> assert Equation(Swap(x, y) >> Swap(y, x), Id(x @ y))
    """
    up_to = staticmethod(Diagram.to_hypergraph)


Diagram.scalar_sliding = SpacialCategory.scalar_sliding.modulo(
    Diagram.to_hypergraph)


class TermBase(balanced.TermBase):  # ty: ignore[unsupported-base]
    """
    A term of a symmetric category, i.e. of the linear kappa calculus: a
    :class:`~discopy.monoidal.TermBase` with exchange, where a :class:`Kappa`
    binds its variables in any order, from anywhere in the context.

    A variable still occurs once and the context of a term is still in the
    order of the occurrences: a kappa is where the wires cross, so that it
    evaluates to a permutation followed by its body, and a term to a
    diagram up to the axioms of symmetric categories, see :class:`Equation`.

    Example
    -------
    >>> x, y, z = map(Ty, "xyz")
    >>> f = Box('f', x @ y, z)
    >>> term = (Swap(y, x) >> f).to_term()
    >>> print(term)
    (y @ x)(lambda x0, x1: f(x1, x0))
    >>> assert term.eval() == Swap(y, x) >> f

    A diagram reads box for box up to its swaps, which a term does not
    remember but as the order of its variables:

    >>> g = Box('g', x, y)
    >>> diagram = Swap(x, x) >> x @ g >> Swap(x, y) >> Swap(y, x) >> f
    >>> print(diagram.to_term())
    (x @ x)(lambda x0, x1: f(x1, g(x0)))
    >>> assert diagram.to_term().eval() == Swap(x, x) >> x @ g >> f
    >>> assert diagram.to_term().eval() != diagram
    >>> assert Equation(diagram.to_term().eval(), diagram)

    A statement may use its variables in any order:

    >>> from discopy.monoidal import let
    >>> k, h = Constant(Box('k', x, y @ x)), Constant(Box('h', x @ y, x))
    >>> term = let(k(Variable('a', x)), lambda b, c: h(c, b))
    >>> assert isinstance(term, TermBase.Let)
    >>> assert term.eval() == k.box >> Swap(y, x) >> h.box
    """
    arrow = Diagram
    strategy = classmethod(balanced.TermBase.strategy.__func__)

    @classmethod
    def rewire(cls, box, arguments):
        """ A permutation is read as its inputs, in the order it gives. """
        return [arguments[i] for i in box.perm]\
            if isinstance(box, Permutation) else None

    @staticmethod
    def wire(functor, wiring: list[int], dom: monoidal.Ty):
        """
        The image under a functor of the wiring from a type to its wires
        at the given indices: that of their permutation in its domain, the
        identity when nothing moves, so that a term evaluates wherever its
        diagram does, e.g. to braids in a braided category.

        Parameters:
            functor : The functor to evaluate the permutation.
            wiring : The index of the input each output reads.
            dom : The type of the inputs.
        """
        return functor(functor.dom.from_permutation(wiring, dom))

    @axiom
    def normal_form_soundness(cls, term: Self) -> AbstractEquation:
        """
        Beta reduction is sound: a term and its normal form evaluate to
        diagrams equal up to the axioms of symmetric categories.
        """
        return Equation(term.eval(), term.normal_form().eval())


@TermBase.extend
class Kappa(TermBase, balanced.Kappa):
    """
    The abstraction of some of the free ``variables`` of the ``body``, in
    any order and from anywhere in its context: they join its stack, which
    stands where the stack of the body does among the variables left, or
    else where the first of the variables did.

    Parameters:
        variables : The variables to bind, in the order of the stack.
        body : The term in which they are bound.
        offset : The number of free variables left of the stack, needed
            when nothing says where it is, no variable and no stack in the
            body: the place for a box with no output.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> f, g = Constant(Box('f', x @ y, x)), Constant(Box('g', x @ x @ y, x))
    >>> a, b, c = Variable('a', x), Variable('b', y), Variable('c', x)
    >>> term = Kappa((b, a), f(a, b))
    >>> assert term == (y @ x)(lambda b, a: f(a, b))
    >>> assert term.stack == y @ x and term.eval() == Swap(y, x) >> f.box
    >>> term = Kappa((c, a), g(a, c, b))
    >>> assert term.freevars == [b] and term.offset == 0
    >>> assert term.eval()\\
    ...     == Diagram.permutation([1, 0, 2], x @ x @ y) >> g.box
    >>> Kappa((a, a), f(a, b))
    Traceback (most recent call last):
        ...
    ValueError: Expected distinct free variables of f(a, b), got a, a.
    """
    unbound = messages.NOT_FREE

    @staticmethod
    def place(variables, body):
        """
        The number of free variables left of the stack: those that are not
        bound and stand left of the stack of the body, or else left of the
        first of the variables it uses, ``None`` when there is neither.
        """
        used = [x for x in variables if x in body.freevars]
        if not body.stack and not used:
            return None
        anchor = body.offset if body.stack else body.freevars.index(used[0])
        return len(set(body.freevars[:anchor]).difference(variables))

    def __init__(self, variables: tuple[cat.Variable, ...],
                 body: cat.TermBase,
                 offset: int | None = None):
        # pylint: disable=super-init-not-called  # no block of variables
        assert_isinstance(body, cat.TermBase)
        self.scan_constants(body)
        self.variables, self.body = tuple(variables), body
        self.offset = self.start(self.variables, body, offset)
        self.freevars = [x for x in body.freevars if x not in self.variables]
        self.cod = body.cod
        self.stack = body.types(self.variables) @ body.stack

    def eval(self, functor=None):
        functor, body = self.identity(functor), self.body
        stack = list(range(len(body.stack)))
        left, _, right = body.context
        source = self.freevars[:self.offset] + list(self.variables) + stack\
            + self.freevars[self.offset:]
        wiring = [source.index(wire) for wire in left + stack + right]
        return self.name_inputs(
            self.wire(functor, wiring, self.dom) >> body.eval(functor))


@TermBase.extend
@dataclass
class Sampler(monoidal.Sampler):
    """
    Samples a term of a symmetric category as a
    :class:`~discopy.monoidal.Sampler` does, each subterm using its
    variables in an order of its own.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> sampler = Sampler(TermBase, iter([0, 1]), [x], "a")
    >>> print(sampler.state(y, (Variable('v', x), Variable('w', x))))
    c0(w, v)
    """
    def shuffle(self, bound):
        """ A rotation of the variables, picked by a choice. """
        start = self.choose(range(len(bound))) if len(bound) > 1 else 0
        return bound[start:] + bound[:start]


Diagram.TermBase = Diagram.ob.TermBase = TermBase


Bubble = Diagram.Box.from_args

export(__name__)
