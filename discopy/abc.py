"""
The abstract base classes for categories.

These mirror the concrete hierarchy of :mod:`discopy` modules: each class adds
the characteristic generator of its categorical structure as an
``abc.abstractmethod``, e.g. :class:`BraidedCategory` is a
:class:`MonoidalCategory` with an abstract :meth:`BraidedCategory.braid`.

Each class also declares its :func:`~discopy.testable.axiom` equations, which
every free category inherits along with the structure they axiomatise:
:class:`Category` states the unitality and associativity of composition; a
law quantifies over the type parameters of its signature, objects of the
category, and over morphisms between them, see
:class:`~discopy.testable.Declaration`; a :class:`DaggerCategory`
adds the involution and contravariance of its dagger; a
:class:`ColouredMonoid` inherits the first two as the unitality and
associativity of its product, its composition; a :class:`Groupoid` is a
dagger category that adds the invertibility of its arrows, which its dagger
inverts; a :class:`DaggerMonoidalCategory` adds the monoidality of its
dagger.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Category
    DaggerCategory
    ColouredMonoid
    Monoid
    NearSemiring
    Groupoid
    Group
    CMonCategory
    Rig
    Ring
    Nat
    MonoidalCategory
    DaggerMonoidalCategory
    SpacialCategory
    PRO
    DelayCategory
    FeedbackCategory
    DataflowCategory
    DaggerDataflowCategory
    TracedCategory
    SpacialTracedCategory
    ResiduatedMonoid
    ClosedMonoidalCategory
    ComonadCategory
    LinearCategory
    Pregroup
    RigidCategory
    PivotalCategory
    BraidedCategory
    PROB
    SymmetricCategory
    PROP
    RigCategory
    Sums
    Additive
    AdditiveComarkov
    AdditiveTraced
    MarkovCategory
    CartesianCategory
    ComarkovCategory
    BiproductCategory
    ClosedSymmetricCategory
    ClosedMarkovCategory
    BalancedCategory
    BalancedTracedCategory
    RibbonCategory
    GoISituation
    CompactCategory
    HypergraphCategory

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        monoidality
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import wraps
from inspect import signature
from operator import index
from types import NoneType
from typing import TYPE_CHECKING, ClassVar, Self, SupportsIndex

from discopy import messages
from discopy.testable import (
    Atom, Bang, Delay, Equation, Equation as AbstractEquation, Head, Hom, L,
    Obj, Objs, Over, Perm, R, Reflexive, Repeat, Tail, Tensor, Testable,
    Plus, TestableGeneric, Under, Unit, Var, Zero, axiom, quotient, rule)
from discopy.utils import (  # noqa: F401  pylint: disable=unused-import
    AxiomError, NamedGeneric, classproperty, factory_name, get_origin)


class Category[C0, C1: Category](Testable[C1], ABC):
    """
    A category is a class with two class variables ``ob, ar``, two attributes
    ``dom, cod`` and two methods ``id, then``.

    This base class also implements syntactic sugar :code:`>>` and :code:`<<`
    for forward and backward composition with the method :code:`then`.

    Example
    -------
    >>> class List(list, Category):
    ...     ob, dom, cod = type(None), None, None
    ...     def then(self, other):
    ...         return self + other
    >>> assert List([1, 2]) >> List([3]) == List([1, 2, 3])
    >>> assert List([3]) << List([1, 2]) == List([1, 2, 3])

    The class variable ``ar`` is the level of the hierarchy a class belongs
    to: the class itself unless it subclasses one decorated with
    :func:`~discopy.utils.category`, e.g. the ``ar`` of a box is its diagram
    category, which is how the composite of two boxes is a diagram.
    """
    ob: ClassVar[type]
    dom: C0
    cod: C0

    ar = classproperty(lambda cls: cls)

    @classmethod
    def typeparams(cls) -> tuple[type, type]:
        """
        What the type parameters of the category stand for, in order: its
        objects ``C0`` and its arrows ``C1``, so that a sequent stated with
        them reads as one of the category it is bound to, see
        :func:`~discopy.testable.position`.

        >>> from discopy.monoidal import Ty, Diagram
        >>> assert Diagram.typeparams() == (Ty, Diagram)
        >>> assert Nat.typeparams() == (NoneType, Nat)
        """
        return cls.ob, cls.ar

    @classmethod
    def Equation(cls, *terms) -> AbstractEquation:
        """
        Construct an equation, using strict equality by default.

        A class that quotients its equations overrides this, e.g. by
        hypergraph isomorphism from symmetric categories on, so an axiom
        built with it is checked up to whatever quotient the category
        defines — and :meth:`~discopy.testable.Axiom.modulo` weakens it
        further.

        Example
        -------
        >>> from discopy.cat import Ob, Box
        >>> f, g = Box("f", Ob("x"), Ob("x")), Box("g", Ob("x"), Ob("x"))
        >>> assert Category.Equation(f, f) and not Category.Equation(f, g)
        """
        return Equation(*terms)

    @classmethod
    def ob_equation(cls, *objects) -> AbstractEquation:
        """
        Construct an equation of objects, using strict equality by default,
        as :meth:`Equation` does of morphisms: what
        :func:`~discopy.testable.inhabits` checks the boundary of a term
        with, so that a category whose objects compare only up to a
        quotient, e.g. :class:`~discopy.stream.Stream`, says which.

        >>> from discopy.monoidal import Ty, Diagram
        >>> assert Diagram.ob_equation(Ty("x"), Ty("x"))
        >>> assert not Diagram.ob_equation(Ty("x"), Ty("y"))
        """
        return Equation(*objects)

    @classmethod
    @abstractmethod
    def id(cls, dom: C0) -> C1:
        """
        Identity morphism on an object :code:`dom: C0`, to be instantiated.

        Parameters:
            dom (C0) : The domain of an identity is also its codomain.
        """

    @abstractmethod
    def then(self, *others: C1) -> C1:
        """
        Sequential composition of `n >= 1` morphisms, to be instantiated.

        Parameters:
            other : The other morphism to compose sequentially.
        """

    def is_composable(self, other: C1) -> bool:
        """
        Whether two morphisms are composable, i.e. the codomain of the first is
        the domain of the second.

        Parameters:
            other : The other morphism.
        """
        return self.cod == other.dom

    def is_parallel(self, other: Category) -> bool:
        """
        Whether two morphisms are parallel, i.e. they have the same
        domain and codomain.

        Parameters:
            other : The other morphism.
        """
        return (self.dom, self.cod) == (other.dom, other.cod)

    @axiom
    def unitality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> AbstractEquation[Hom[C1, A, B]]:
        """ Left and right unitality of composition. """
        return cls.Equation(
            cls.id(f.dom).then(f), f, f.then(cls.id(f.cod)))

    @axiom
    def associativity[A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C], h: Hom[C1, C, D]
    ) -> AbstractEquation[Hom[C1, A, D]]:
        """ Associativity of composition. """
        return cls.Equation(
            f.then(g).then(h), f.then(g.then(h)))

    __rshift__ = __llshift__ = lambda self, other: self.then(other)
    __lshift__ = __lrshift__ = lambda self, other: other.then(self)

    @rule
    def ax[X: Obj[C0]](cls, x: Var[C0, X]) -> Hom[C1, X, X]:
        """ The axiom rule: the identity on an object. """
        return cls.id(x)

    @rule
    def cut[A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C]) -> Hom[C1, A, C]:
        """ The cut rule: the composition of two morphisms. """
        return f.then(g)


class DaggerCategory[C0, C1: DaggerCategory](Category[C0, C1]):
    """
    A `dagger category <https://ncatlab.org/nlab/show/dagger+category>`_ is a
    :class:`Category` with a method :code:`dagger` for the identity-on-objects
    contravariant involution, i.e. such that
    ``(f >> g).dagger() == g.dagger() >> f.dagger()``
    and ``f.dagger().dagger() == f``.

    Its laws are stated here rather than on :class:`Category`, so that a
    category with no dagger does not have to declare them inapplicable,
    and the one that needs a tensor too is stated on
    :class:`DaggerMonoidalCategory`.
    """
    @abstractmethod
    def dagger(self) -> C1:
        """ The dagger of a morphism, to be instantiated. """

    @classmethod
    def has_dagger(cls) -> bool:
        """
        Whether the morphisms of the category have a dagger, true unless
        it depends on a parameter, as for
        :class:`~discopy.interaction.Compact` over a category with none.
        """
        return True

    @axiom
    def dagger_involution[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, B]]:
        """ The dagger is involutive. """
        return cls.Equation(f.dagger().dagger(), f)

    @axiom
    def dagger_contravariance[A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[Hom[C1, C, A]]:
        """ The dagger reverses composition. """
        return cls.Equation(
            f.then(g).dagger(), g.dagger().then(f.dagger()))


class ColouredMonoid[C0, C1: ColouredMonoid](Category[C0, C1]):
    """
    A coloured monoid is a category whose sequential composition ``then`` is
    given by a monoidal ``tensor``, with the objects ``C0`` (its colours) as
    the boundaries of its morphisms.

    An ordinary :obj:`Monoid` is the special case with a single, trivial
    colour, i.e. :class:`type(None)`. We do not enforce this so
    that e.g. :class:`monoidal.Ty` can take colours as objects.
    """
    if TYPE_CHECKING:
        def __len__(self) -> int:
            """ The number of generating objects inside, assumed free. """

        def __getitem__(self, key) -> C1:
            """ The slices of a free monoid, assumed to stay inside it. """

    @property
    def is_atomic(self) -> bool:
        """
        Whether an element is atomic, i.e. a generator: by default, one of
        length 1.

        >>> assert Nat(1).is_atomic and not Nat(2).is_atomic
        """
        return len(self) == 1

    @classmethod
    def id(cls: type[C1], dom: C0 | None = None) -> C1:
        """The monoidal unit, i.e. the empty tensor ``cls()``."""
        return cls()

    @classmethod
    def unit(cls: type[C1], colour: C0 | None = None) -> C0 | C1:
        """
        The unit at a colour, i.e. the identity on it.

        It need not be an element of the monoid, which is why it may land in
        ``C0``: the layers of :class:`monoidal.Layer` are closed under
        ``tensor`` but the empty one is a type rather than a layer.
        """
        return cls.id(colour)

    @abstractmethod
    def tensor(self, *objects: C1) -> C1:
        """ The n-ary product of a monoid for ``n > 0``. """

    def then(self, *others: C1) -> C1:
        """Sequential composition, given by the monoid product."""
        return self.tensor(*others)

    @axiom
    def then_is_tensor[A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[Hom[C1, A, C]]:
        """ Sequential composition is the monoid product. """
        return cls.Equation(f.then(g), f.tensor(g))

    @classmethod
    def cast(cls: type[C1], atoms) -> C1:
        """
        The element of a tuple of atoms, or of a single atom; an element of
        the monoid is unchanged.

        Parameters:
            atoms : An element, a tuple of atoms or a single atom.

        >>> assert Nat.cast(2) == Nat(2) == Nat.cast(Nat(2))
        """
        if isinstance(atoms, cls):
            return atoms
        if isinstance(atoms, tuple):
            return cls(*atoms)
        return cls(atoms)  # ty: ignore[too-many-positional-arguments]

    @classmethod
    def whisker(cls: type[C1], other: C0 | C1) -> C1:
        """
        Do nothing if ``other`` is already a morphism else apply :meth:`id`.

        Parameters:
            other : The object or morphism to be tensored on the left or right.
        """
        return other if isinstance(other, cls) else cls.id(other)

    def __matmul__(self, other):
        return self.tensor(other)

    def __rmatmul__(self: C1, other):
        return self.whisker(other).tensor(self)


class Monoid[C1: Monoid](ColouredMonoid[NoneType, C1]):
    """ A monoid is a coloured monoid with a single, trivial colour. """
    ob = NoneType
    dom = cod = None

    @classmethod
    def whisker(cls: type[C1], other) -> C1:
        """
        Do nothing if ``other`` is an element, else raise ``TypeError``: the
        product ``@`` of a monoid takes elements on either side, so its one
        colour does not whisker as the colours of a coloured monoid do.

        Parameters:
            other : The element to be tensored on the left.

        >>> None @ Nat(2)
        Traceback (most recent call last):
            ...
        TypeError: Expected abc.Nat, got NoneType instead.
        """
        if not isinstance(other, cls):
            raise TypeError(messages.TYPE_ERROR.format(
                factory_name(cls), factory_name(type(other))))
        return other


class NearSemiring[C0, C1: NearSemiring](ColouredMonoid[C0, C1]):
    """
    A right `near-semiring <https://ncatlab.org/nlab/show/near-ring>`_ with
    a two-sided zero is a coloured monoid, its tensor ``@`` the product and
    ``cls()`` the one, with a second monoid, the sum :meth:`oplus`, also
    written ``|``, with unit :meth:`zero`, over which the product
    distributes on the right and whose zero annihilates the product on both
    sides. The sum need not commute and the product need not distribute on
    the left: it is a rig without those two laws, see :cite:t:`RivasEtAl15`.

    These are the objects of a :class:`RigCategory` in normal form, which
    satisfy on the nose the laws its arrows make identities, the right
    distributor and the annihilators, while the left distributor and the
    symmetry of the sum are arrows.

    Example
    -------
    >>> from discopy.python import Ty
    >>> x, y, z = Ty(int), Ty(str), Ty(bool)
    >>> assert (x | y) @ z == x @ z | y @ z
    >>> assert Ty.zero() @ x == Ty.zero() == x @ Ty.zero()
    """
    @abstractmethod
    def oplus(self, *others: C1) -> C1:
        """ The sum of an element with ``n >= 0`` others. """

    def __or__(self, other: C1) -> C1:
        return self.oplus(other)

    @classmethod
    @abstractmethod
    def zero(cls) -> C1:
        """ The unit of the sum. """

    if TYPE_CHECKING:
        @property
        def summands(self) -> tuple[C1, ...]:
            """ The products the element is the sum of, in order. """

    @axiom
    def plus_associativity(
            cls, x: Self, y: Self, z: Self) -> Equation[Self]:
        """ The sum is associative. """
        return cls.Equation((x | y) | z, x | (y | z))

    @axiom
    def plus_unitality(cls, x: Self) -> Equation[Self]:
        """ The zero is the unit of the sum, on both sides. """
        return cls.Equation(cls.zero() | x, x, x | cls.zero())

    @axiom
    def distributivity_right(
            cls, x: Self, y: Self, z: Self) -> Equation[Self]:
        """ The product distributes over the sum on the right. """
        return cls.Equation((x | y) @ z, x @ z | y @ z)

    @axiom
    def annihilation(cls, x: Self) -> Equation[Self]:
        """ The zero annihilates the product on both sides. """
        zero = cls.zero()
        return cls.Equation(zero @ x, zero, x @ zero)


class Groupoid[C0, C1: Groupoid](DaggerCategory[C0, C1]):
    """
    A groupoid is a category in which every arrow is invertible, its inverse
    being its dagger: a dagger category whose dagger is the inverse.
    """
    @abstractmethod
    def dagger(self) -> C1:
        """ The inverse of an arrow. """

    @axiom
    def invertibility[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]
    ) -> Equation[tuple[Hom[C1, A, A], Hom[C1, B, B]]]:
        """ An arrow followed or preceded by its dagger is an identity. """
        return cls.Equation(
            (f.then(f.dagger()), f.dagger().then(f)),
            (cls.id(f.dom), cls.id(f.cod)))


class Group[C1: Group](
        Groupoid[type(None), C1],  # ty: ignore[invalid-type-form]
        Monoid[C1]):
    """
    A group is a monoid whose elements are invertible, i.e. a groupoid with
    a single object :obj:`None`, which every element goes from and to.
    """


class CMonCategory[C0, C1: CMonCategory](Category[C0, C1]):
    """
    A `CMon-enriched category
    <https://ncatlab.org/nlab/show/CMon-enriched+category>`_ is a category
    whose homs are commutative monoids, with the sum ``+`` of parallel
    arrows and the :meth:`zero` between any two objects as unit, such that
    composition is bilinear: it distributes over sums on either side and
    the zero absorbs it.

    Example
    -------
    >>> from discopy.scalar import Natural
    >>> f, g = Natural(2), Natural(3)
    >>> assert f + g == g + f == Natural(5)
    >>> assert sum([f, g]) == f + g and f + Natural.zero() == f
    """
    @abstractmethod
    def __add__(self, other: C1) -> C1:
        """ The sum of two parallel arrows. """

    def __radd__(self, other):
        """ The sum starting from ``0``, as the builtin :func:`sum` does. """
        return self if other == 0 else NotImplemented

    @classmethod
    @abstractmethod
    def zero(cls, dom: C0, cod: C0) -> C1:
        """ The zero arrow, the unit of the sum, from ``dom`` to ``cod``. """

    @axiom
    def sum_associativity[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, A, B], h: Hom[C1, A, B]
    ) -> Equation[Hom[C1, A, B]]:
        """ The sum of arrows is associative. """
        return cls.Equation((f + g) + h, f + (g + h))

    @axiom
    def sum_commutativity[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, A, B]
    ) -> Equation[Hom[C1, A, B]]:
        """ The sum of arrows is commutative. """
        return cls.Equation(f + g, g + f)

    @axiom
    def sum_unitality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, B]]:
        """ The zero is a unit for the sum, on either side. """
        zero = cls.zero(f.dom, f.cod)
        return cls.Equation(zero + f, f, f + zero)

    @axiom
    def bilinearity[A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, B, C], g: Hom[C1, B, C], h: Hom[C1, A, B],
            k: Hom[C1, C, D]
    ) -> Equation[tuple[Hom[C1, A, C], Hom[C1, B, D]]]:
        """ Composition distributes over the sum, on either side. """
        return cls.Equation(
            (h.then(f + g), (f + g).then(k)),
            (h.then(f) + h.then(g), f.then(k) + g.then(k)))

    @axiom
    def zero_absorption[A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[tuple[Hom[C1, A, C], Hom[C1, A, C]]]:
        """ Composing with a zero gives the zero, on either side. """
        return cls.Equation(
            (cls.zero(f.dom, f.cod).then(g), f.then(cls.zero(g.dom, g.cod))),
            (cls.zero(f.dom, g.cod), cls.zero(f.dom, g.cod)))

    @rule
    def plus[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, A, B]) -> Hom[C1, A, B]:
        """ The sum of two parallel arrows is parallel to them. """
        return f + g

    @rule
    def nil[A: Obj[C0], B: Obj[C0]](
            cls, a: Var[C0, A], b: Var[C0, B]) -> Hom[C1, A, B]:
        """ The zero goes between the objects it is given. """
        return cls.zero(a, b)


class Rig[C1: Rig](
        CMonCategory[type(None), C1],  # ty: ignore[invalid-type-form]
        Monoid[C1]):
    """
    A `rig <https://ncatlab.org/nlab/show/rig>`_, a ring without negatives,
    is a monoid whose elements also have a commutative sum over which the
    product distributes: a :class:`CMonCategory` with a single object, as a
    :class:`Group` is a :class:`Groupoid` with one. Its product is its
    composition, and :meth:`~CMonCategory.zero` ignores its two objects.

    Its zero and one are the ``zero()`` and ``id()`` of the class, and its
    laws are those of a CMon-category: :meth:`~CMonCategory.bilinearity` is
    distributivity, :meth:`~CMonCategory.zero_absorption` the zero absorbing
    the product. Rigs of scalars are in :mod:`~discopy.scalar`.

    Example
    -------
    >>> assert issubclass(Rig, CMonCategory) and issubclass(Rig, Monoid)
    >>> assert Rig.sum_commutativity.name == "sum_commutativity"
    """


class Ring[C1: Ring](Rig[C1]):
    """
    A `ring <https://ncatlab.org/nlab/show/ring>`_ is a :class:`Rig` whose
    elements have negatives, their inverses for the sum.

    Example
    -------
    >>> assert issubclass(Ring, Rig) and "negation" in Ring.axioms
    """
    @abstractmethod
    def __neg__(self) -> C1:
        """ The negative of an element, its inverse for the sum. """

    def __sub__(self, other):
        return self + -other

    @axiom
    def negation[A: Obj[NoneType], B: Obj[NoneType]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, B]]:
        """ An element plus its negative is the zero, on either side. """
        return cls.Equation(
            f + -f, cls.zero(f.dom, f.cod), -f + f)

    @rule
    def minus[A: Obj[NoneType], B: Obj[NoneType]](
            cls, f: Hom[C1, A, B]) -> Hom[C1, A, B]:
        """ The negative of an element is parallel to it. """
        return -f


@dataclass
class Nat(Monoid["Nat"]):
    """
    ``Nat`` is the free monoid on one generator, i.e. the natural numbers
    with addition as tensor. It is also a sequence over its unary encoding:
    :meth:`__len__` gives back the natural number itself and slicing reads
    it off as a sequence of ``1``'s, e.g. ``Nat(3)[:1] == Nat(1)``.

    It is the sort of a law's number variable ``N: Nat`` too, see
    :class:`~discopy.testable.Declaration`, and :meth:`__index__` lets it stand
    wherever a number of copies or legs does, e.g. ``x ** Nat(2) == x @ x``
    and ``spiders(Nat(2), 1, x)``.

    Parameters:
        n : The natural number.
    """
    n: int = 0

    def __post_init__(self):
        if index(self.n) < 0:
            raise ValueError(f"Expected a natural number, got {self.n}.")

    def tensor(self, *others: Nat) -> Nat:
        if any(not isinstance(other, Nat) for other in others):
            return NotImplemented  # This allows whiskering on the left.
        return type(self)(self.n + sum(other.n for other in others))

    def __len__(self) -> int:
        return self.n

    def __pow__(self, n_times: SupportsIndex) -> "Nat":
        return type(self)(index(n_times) * self.n)

    def dagger(self) -> "Nat":
        """ The dagger of a commutative monoid, i.e. the identity. """
        return self

    def __index__(self) -> int:
        return self.n

    def __hash__(self) -> int:
        return hash(self.n)

    def __str__(self) -> str:
        return f"Nat({self.n})"

    def __getitem__(self, key: int | slice) -> Nat:
        """
        Slicing a natural number reads it off as a sequence of ``1``'s.

        Parameters:
            key : An integer or a slice.
        """
        if isinstance(key, slice):
            return type(self)(len(range(self.n)[key]))
        if key >= self.n or key < -self.n:
            raise IndexError
        return type(self)(1)

    def to_tree(self) -> dict:
        """ The tree of a natural number, see :func:`~discopy.utils.dumps`. """
        return {"factory": factory_name(type(self)), "n": self.n}

    @classmethod
    def from_tree(cls, tree: dict) -> Nat:
        """ The natural number of a tree, see :func:`~discopy.utils.loads`. """
        return cls(tree["n"])

    @classmethod
    def strategy(cls, *, max_size=3, **_):
        """
        Generate natural numbers up to ``max_size``, so that a category
        whose objects they are, e.g. :class:`~discopy.matrix.Matrix`, and a
        law with a number variable ``N: Nat`` quantify over them like any
        other :class:`~discopy.testable.Testable`.
        """
        from hypothesis import strategies as st

        return st.integers(min_value=0, max_value=max_size).map(cls)

    @classmethod
    def generator_strategy(cls, **_):
        """ Generate the one generator, ``Nat(1)``. """
        from hypothesis import strategies as st

        return st.just(cls(1))


Nat.canonical = Nat(2)
""" The number of a law's :meth:`~discopy.testable.Declaration.canonical`
instance, the least that is neither the unit nor a single wire. """


class MonoidalCategory[C0: ColouredMonoid, C1: MonoidalCategory](
        Category[C0, C1]):
    """
    A monoidal category is a :class:`Category` with a method :code:`tensor` for
    both its objects and its morphisms.

    This base class also implements syntactic sugar :code:`@` for whiskering.

    A ``trace`` defined in a subclass, in the positional form
    ``trace(n, left)``, takes the keyword form ``trace(dom=, cod=, mem=)``
    of :meth:`FeedbackCategory.feedback` too, through
    :meth:`FeedbackCategory.keyword_form`, whether the subclass declares
    :class:`TracedCategory` or only has a trace, as
    :class:`~discopy.matrix.Matrix` and :class:`~discopy.hypergraph.Hypergraph`
    do: the hook is here so that it fires for those too.
    """
    def __init_subclass__(cls, **kwargs):
        super().__init_subclass__(**kwargs)
        if "trace" in vars(cls):
            cls.trace = FeedbackCategory.keyword_form(vars(cls)["trace"])

    @abstractmethod
    def tensor(self, *others: C1) -> C1:
        """
        Parallel composition with ``n >= 0`` other morphisms, to be
        instantiated.

        Parameters:
            others : The other morphisms to compose in parallel.

        Example
        -------
        >>> from discopy.monoidal import Ty, Box
        >>> f, g = Box("f", Ty("x"), Ty("y")), Box("g", Ty("y"), Ty("z"))
        >>> assert f.tensor() == f and f.tensor(g, f) == f @ g @ f
        """

    @classmethod
    def whisker(cls, other: C0 | C1) -> C1:
        """
        Do nothing if ``other`` is already a morphism else apply :meth:`id`.

        Parameters:
            other : The object or morphism to be tensored on the left or right.
        """
        return (
            other  # ty: ignore[invalid-return-type]
            if isinstance(other, MonoidalCategory) else cls.id(other))

    def __matmul__(self, other):
        return self.tensor(self.whisker(other))

    def __rmatmul__(self: C1, other):
        return self.whisker(other).tensor(self)

    @axiom
    def bifunctoriality[
            A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0], U: Obj[C0],
            V: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D], h: Hom[C1, B, U],
            k: Hom[C1, D, V]
    ) -> Equation[Hom[C1, Tensor[A, C], Tensor[U, V]]]:
        """ Bifunctoriality of the tensor, i.e. the interchange law. """
        return cls.Equation(
            f @ g >> h @ k, (f >> h) @ (g >> k))

    @axiom
    def tensor_unitality[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[X, Y], Tensor[X, Y]]]:
        """ Preservation of identities by tensor. """
        return cls.Equation(cls.id(x) @ cls.id(y), cls.id(x @ y))

    @axiom
    def tensor_associativity[
            A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0], U: Obj[C0],
            V: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D], h: Hom[C1, U, V]
    ) -> Equation[Hom[C1, Tensor[A, C, U], Tensor[B, D, V]]]:
        """ Associativity of the tensor of morphisms. """
        return cls.Equation((f @ g) @ h, f @ (g @ h))

    @axiom
    def tensor_unit[A: Obj[C0], B: Obj[C0]](
            cls, unit: Var[C0, Unit[C0]], f: Hom[C1, A, B]
    ) -> Equation[Hom[C1, A, B]]:
        """ The unit object is a unit for the tensor of morphisms. """
        return cls.Equation(unit @ f, f, f @ unit)

    @axiom
    def left_whiskering[X: Obj[C0], A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, x: Var[C0, X], f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[Hom[C1, Tensor[X, A], Tensor[X, C]]]:
        """ Whiskering on the left is a functor. """
        return cls.Equation(x @ (f >> g), x @ f >> x @ g)

    @axiom
    def right_whiskering[X: Obj[C0], A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, x: Var[C0, X], f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[Hom[C1, Tensor[A, X], Tensor[C, X]]]:
        """ Whiskering on the right is a functor. """
        return cls.Equation((f >> g) @ x, f @ x >> g @ x)

    @axiom
    def tensor_whiskering[A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D]
    ) -> Equation[Hom[C1, Tensor[A, C], Tensor[B, D]]]:
        """
        The tensor of two morphisms is the first whiskered by the domain of
        the second, then the second whiskered by the codomain of the first:
        with the laws above, those of a strict premonoidal category, which
        unlike :meth:`bifunctoriality` hold of :mod:`~discopy.monoidal`.
        """
        return cls.Equation(f @ g, f @ g.dom >> f.cod @ g)

    @rule
    def mix[A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D]
    ) -> Hom[C1, Tensor[A, C], Tensor[B, D]]:
        """ The mix rule: the tensor of two morphisms. """
        return f.tensor(g)


class DaggerMonoidalCategory[C0: ColouredMonoid, C1: DaggerMonoidalCategory](
        DaggerCategory, MonoidalCategory):
    """
    A dagger monoidal category is a :class:`DaggerCategory` and a
    :class:`MonoidalCategory` whose dagger distributes over the tensor, see
    :cite:t:`Selinger10`.
    """
    @axiom
    def dagger_monoidality[A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D]
    ) -> Equation[Hom[C1, Tensor[B, D], Tensor[A, C]]]:
        """ The dagger distributes over the tensor. """
        return cls.Equation(
            (f @ g).dagger(), f.dagger() @ g.dagger())


DaggerMonoidalCategory.__orig_bases__ = tuple(
    base[*DaggerMonoidalCategory.__type_params__]
    for base in (DaggerCategory, MonoidalCategory)
) + DaggerMonoidalCategory.__orig_bases__[2:]


class SpacialCategory[
        C0: ColouredMonoid, C1: SpacialCategory](MonoidalCategory[C0, C1]):
    """
    A spacial category is a :class:`MonoidalCategory` where scalars slide:
    a scalar ``s : I -> I`` on the left of any morphism is the same scalar on
    its right, see :cite:t:`Selinger10`. Its diagrams are planar up to the
    face each scalar lies in, i.e. a component that touches nothing else can
    be lifted out of the plane and put down anywhere, see
    :meth:`~discopy.cmap.CMap.match`.
    """
    @axiom
    def scalar_sliding[A: Obj[C0], B: Obj[C0]](
            cls, scalar: Hom[C1, Unit[C0], Unit[C0]], f: Hom[C1, A, B])\
            -> Equation[Hom[C1, A, B]]:
        """ A scalar on the left of a morphism is a scalar on its right. """
        return cls.Equation(scalar @ f, f @ scalar)


class PRO[C1: PRO](MonoidalCategory[Nat, C1]):
    """
    A PRO is a :class:`MonoidalCategory` whose objects are the natural
    numbers :class:`Nat`, i.e. the free monoidal category on one generator.
    """


class DelayCategory[C0, C1: DelayCategory](Category[C0, C1]):
    """
    A delay category is a :class:`Category` with an endofunctor
    :meth:`delay`, the part of a :class:`FeedbackCategory` that needs no
    tensor. :mod:`~discopy.feedback.cat` is the free one.
    """
    def delay(self, n_steps: int = 1) -> C1:
        """
        The delay endofunctor applied to a morphism, the identity by default.

        Parameters:
            n_steps : The number of time steps to delay.
        """
        del n_steps
        return self  # ty: ignore[invalid-return-type]

    @classmethod
    def wait(cls, dom: C0) -> C1:
        """
        The component at ``dom`` of the wait, the natural transformation from
        the identity to the :meth:`delay`, the identity by default as the
        delay is: a category that delays overrides both.

        Parameters:
            dom : The object to wait on.
        """
        return cls.id(dom)

    @axiom
    def wait_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, Delay[C1, B]]]:
        """ The wait is natural: a morphism slides through it. """
        return cls.Equation(
            f.then(cls.wait(f.cod)), cls.wait(f.dom).then(f.delay()))

    @rule
    def waiting[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Hom[C1, X, Delay[C1, X]]:
        """ The wait on an object, from it to its delay. """
        return cls.wait(x)

    @axiom
    def delay_unit[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, B]]:
        """ Delaying by no time step is the identity. """
        return cls.Equation(f.delay(0), f)

    @axiom
    def delay_composition[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]
    ) -> Equation[Hom[
            C1, Delay[C1, Delay[C1, A]], Delay[C1, Delay[C1, B]]]]:
        """ Delaying twice is delaying by two time steps. """
        return cls.Equation(f.delay().delay(), f.delay(2))

    @rule
    def delaying[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Hom[C1, Delay[C1, A], Delay[C1, B]]:
        """ The delay of a morphism by one time step. """
        return f.delay()


class FeedbackCategory[
        C0: ColouredMonoid, C1: FeedbackCategory](
            DelayCategory[C0, C1], MonoidalCategory[C0, C1]):
    """
    A feedback category is a :class:`MonoidalCategory` and a
    :class:`DelayCategory` whose delay is monoidal, with an operator
    :meth:`feedback` from morphisms ``x @ m.delay() -> y @ m`` to morphisms
    ``x -> y``, see :cite:t:`KatisEtAl02` and :cite:t:`DiLavoreEtAl22`.

    The laws of feedback are stated once here: vanishing, joining, strength,
    tightening and sliding, with a sixth that neither paper states, the
    delay preserves the feedback. A :class:`TracedCategory` is a feedback
    category whose delay is the identity.
    """
    @abstractmethod
    def feedback(
            self, n: int | None = None, left: bool = False, *,
            dom: C0 | None = None, cod: C0 | None = None,
            mem: C0 | None = None) -> C1:
        """
        The feedback operator on a morphism ``dom @ mem.delay() -> cod @ mem``
        giving a morphism ``dom -> cod``, to be instantiated.

        The keyword form ``dom``, ``cod``, ``mem`` is primary and the
        positional form ``n`` its fallback, the memory being the last ``n``
        objects of the codomain, the first when ``left``: the two forms are
        exclusive, see :meth:`split_memory`.

        Parameters:
            n : The number of objects to feed back.
            left : Whether to feed back on the left rather than the right.
            dom : The domain of the feedback.
            cod : The codomain of the feedback.
            mem : The memory to feed back.
        """

    @axiom
    def vanishing[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, B]]:
        """ Feeding back the unit does nothing. """
        return cls.Equation(f.feedback(0), f)

    @axiom
    def joining[X: Obj[C0], Y: Obj[C0], M: Obj[C0], N: Obj[C0]](
            cls, f: Hom[C1, Tensor[X, Delay[C1, Tensor[M, N]]],
                        Tensor[Y, M, N]],
            x: Var[C0, X], y: Var[C0, Y], m: Var[C0, M], n: Var[C0, N]
    ) -> Equation[Hom[C1, X, Y]]:
        """ Feeding back a tensor is feeding back its factors in turn. """
        return cls.Equation(
            f.feedback(dom=x, cod=y, mem=m @ n),
            f.feedback(dom=x @ cls.id(m).delay().dom, cod=y @ m, mem=n
                       ).feedback(dom=x, cod=y, mem=m))

    @axiom
    def strength[
            U: Obj[C0], V: Obj[C0], X: Obj[C0], Y: Obj[C0], M: Obj[C0]](
            cls, e: Hom[C1, U, V],
            f: Hom[C1, Tensor[X, Delay[C1, M]], Tensor[Y, M]],
            x: Var[C0, X], y: Var[C0, Y], m: Var[C0, M]
    ) -> Equation[Hom[C1, Tensor[U, X], Tensor[V, Y]]]:
        """ Feedback commutes with tensoring a morphism on the left. """
        return cls.Equation(
            e @ f.feedback(dom=x, cod=y, mem=m),
            (e @ f).feedback(dom=e.dom @ x, cod=e.cod @ y, mem=m))

    @axiom
    def tightening[
            W: Obj[C0], X: Obj[C0], Y: Obj[C0], Z: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[X, Delay[C1, M]], Tensor[Y, M]],
            g: Hom[C1, W, X], h: Hom[C1, Y, Z],
            x: Var[C0, X], y: Var[C0, Y], m: Var[C0, M]
    ) -> Equation[Hom[C1, W, Z]]:
        """ Feedback is natural in its domain and its codomain. """
        return cls.Equation(
            (g @ cls.id(m).delay() >> f >> h @ m).feedback(
                dom=g.dom, cod=h.cod, mem=m),
            g >> f.feedback(dom=x, cod=y, mem=m) >> h)

    @axiom
    def sliding[X: Obj[C0], Y: Obj[C0], M: Obj[C0], N: Obj[C0]](
            cls, f: Hom[C1, Tensor[X, Delay[C1, M]], Tensor[Y, N]],
            k: Hom[C1, N, M], x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, X, Y]]:
        """
        A morphism slides around the feedback, delayed on its way back in:
        the memory is its codomain on one side and its domain on the other.
        """
        return cls.Equation(
            (f >> y @ k).feedback(dom=x, cod=y, mem=k.cod),
            (x @ k.delay() >> f).feedback(dom=x, cod=y, mem=k.dom))

    @axiom
    def delay_feedback[X: Obj[C0], Y: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[X, Delay[C1, M]], Tensor[Y, M]],
            x: Var[C0, X], y: Var[C0, Y], m: Var[C0, M]
    ) -> Equation[Hom[C1, Delay[C1, X], Delay[C1, Y]]]:
        """
        The delay preserves the feedback, i.e. it is a feedback functor: the
        law a feedback category needs to embed in a compact semicategory,
        whose half-delays compose to it, see :mod:`~discopy.semicompact`.
        """
        delayed = [cls.id(typ).delay().dom for typ in (x, y, m)]
        return cls.Equation(
            f.feedback(dom=x, cod=y, mem=m).delay(),
            f.delay().feedback(**dict(zip(("dom", "cod", "mem"), delayed))))

    @rule
    def feedback_right[Γ: Obj[C0], Δ: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, Delay[C1, M]], Tensor[Δ, M]],
            mem: Var[C0, M]) -> Hom[C1, Γ, Δ]:
        """ The feedback of a memory on the right. """
        return f.feedback(mem=mem)

    def split_memory(
            self, n: int | None = None, left: bool = False, *,
            dom: C0 | None = None, cod: C0 | None = None, mem: C0 | None = None
            ) -> tuple[C0, C0, C0]:
        """
        The domain, codomain and memory of a feedback or a trace, read off
        either form of :meth:`FeedbackCategory.feedback`: the memory is
        ``mem``, or the objects of the codomain beside ``cod``, or the last
        ``n`` objects of the codomain, the first when ``left``, one by
        default; the domain and codomain default to what the memory leaves.
        Each of them is cast into the type of the codomain, e.g. an integer
        into the :class:`Nat` of a :class:`~discopy.matrix.Matrix`.

        Example
        -------
        >>> from discopy.feedback import Ty, Box
        >>> x, y, m = map(Ty, "xym")
        >>> f = Box("f", x @ m.delay(), y @ m)
        >>> assert f.split_memory() == f.split_memory(mem=m) == (x, y, m)
        >>> assert f.split_memory(cod=y) == f.split_memory(1) == (x, y, m)
        """
        if n is not None and (dom, cod, mem) != (None, None, None):
            raise TypeError(messages.FEEDBACK_FORMS)
        dom, cod, mem = (x if x is None else type(self.cod).cast(x)
                         for x in (dom, cod, mem))
        if mem is None:
            size = len(self.cod) - len(cod) if cod is not None\
                else 1 if n is None else n
            if not 0 <= size <= len(self.cod):
                raise ValueError(
                    messages.NOT_SPLITTABLE.format(size, self.cod))
            mem = self.cod[:size] if left\
                else self.cod[len(self.cod) - size:]
        size = len(mem)
        if size > min(len(self.dom), len(self.cod)):
            raise ValueError(messages.NOT_SPLITTABLE.format(size, self))
        if dom is None:
            dom = self.dom[size:] if left else self.dom[:len(self.dom) - size]
        if cod is None:
            cod = self.cod[size:] if left else self.cod[:len(self.cod) - size]
        return dom, cod, mem

    def memory_size(self, mem: C0) -> int:
        """
        The number of objects in a memory, as the positional form of
        :meth:`FeedbackCategory.feedback` counts them, i.e. its length.

        Parameters:
            mem : The memory.
        """
        return len(mem)

    @staticmethod
    def keyword_form(trace: Callable) -> Callable:
        """
        A method in the positional form ``(n, left)``, e.g. a trace, that
        takes the keyword form ``dom``, ``cod``, ``mem`` of :meth:`feedback`
        as well, the two forms exclusive: the memory is read off the boundary
        with :meth:`split_memory`, checked to be what the codomain feeds back
        and passed on as its :meth:`memory_size`, those of
        :class:`FeedbackCategory` when the class has none, e.g. a
        :class:`~discopy.matrix.Matrix`. The domain is checked on the result,
        since the boundary takes in the delay of the memory when the trace is
        the :meth:`TracedCategory.feedback` of a category that labels the two
        apart, e.g. a :class:`~discopy.drawing.Drawing`. The positional form is
        split too, so that an ``n`` the boundary cannot spare raises
        ``ValueError`` in either form. A method that takes ``mem`` already is
        returned as it is, so that a class wraps the trace it defines once,
        whichever trace that one calls.

        Parameters:
            trace : The method in its positional form.

        Example
        -------
        >>> from discopy.matrix import Matrix
        >>> f = Matrix[bool]([[1, 1], [0, 0]], 2, 2)
        >>> assert f.trace(mem=1) == f.trace() != f.trace(mem=1, left=True)
        >>> assert FeedbackCategory.keyword_form(Matrix.trace) is Matrix.trace
        >>> f.trace(3)
        Traceback (most recent call last):
            ...
        ValueError: Cannot split 3 atoms off Nat(2).
        """
        if "mem" in signature(trace).parameters:
            return trace

        @wraps(trace)
        def method(self, n: int | None = None, left: bool = False, *,
                   dom=None, cod=None, mem=None):
            split_memory, memory_size = (
                getattr(type(self), name, getattr(FeedbackCategory, name))
                for name in ("split_memory", "memory_size"))
            if (dom, cod, mem) == (None, None, None):
                split_memory(self, n, left)
                return trace(self, left=left) if n is None\
                    else trace(self, n, left)
            dom, cod, mem = split_memory(
                self, n, left, dom=dom, cod=cod, mem=mem)
            if self.cod != (mem @ cod if left else cod @ mem):
                raise AxiomError(messages.NOT_TRACEABLE.format(self, mem))
            result = trace(self, memory_size(self, mem), left)
            if result.dom != dom:
                raise AxiomError(messages.NOT_TRACEABLE.format(self, mem))
            return result
        method.__signature__ = signature(method, follow_wrapped=False)
        return method


def monoidality(functor: Callable, category, x, y, unit, f, g, h) -> tuple:
    """
    The two sides of the laws of a monoidal endofunctor of a category, given
    on objects and morphisms alike, e.g. ``lambda t: t.head``: it preserves
    the tensor and the unit of objects, then the identity, the composition
    and the tensor of morphisms.

    Parameters:
        functor : The endofunctor, on objects and morphisms.
        category : The category it is an endofunctor of.
        x, y : Two objects.
        unit : The unit object.
        f, g, h : Three morphisms, ``f`` and ``g`` composable.
    """
    return ((functor(x @ y), functor(unit), functor(category.id(x)),
             functor(f >> g), functor(f @ h)),
            (functor(x) @ functor(y), unit, category.id(functor(x)),
             functor(f) >> functor(g), functor(f) @ functor(h)))


class DataflowCategory[
        C0: ColouredMonoid, C1: DataflowCategory](FeedbackCategory[C0, C1]):
    """
    A dataflow category is a :class:`FeedbackCategory` with two monoidal
    endofunctors :attr:`head` and :attr:`tail`, on its objects and its
    morphisms, and a natural isomorphism :meth:`followed_by` from
    ``x.head @ x.tail.delay()`` to ``x``, see :cite:t:`DiLavoreEtAl22`: a
    morphism is a process on streams, its head the first step and its tail
    the steps after it, which the followed-by, the ``fby`` of Lucid, puts
    back together.

    Writing ``H``, ``T`` and ``D`` for the head, the tail and the delay, and
    ``1`` for the constant functor to the unit, its laws are that ``H`` and
    ``T`` are monoidal, the functor equations ``H∘H = H``, ``T∘H = 1``,
    ``H∘D = 1`` and ``T∘D = Id``, each checked on an object and a morphism
    at once, and that the followed-by is natural and the identity on a
    delay. :mod:`~discopy.dataflow` is the free one, up to the functor into
    :class:`~discopy.stream.Stream`.
    """
    @property
    @abstractmethod
    def head(self) -> C1:
        """ The head of a morphism, to be instantiated. """

    @property
    @abstractmethod
    def tail(self) -> C1:
        """ The tail of a morphism, to be instantiated. """

    @classmethod
    @abstractmethod
    def followed_by(cls, dom: C0) -> C1:
        """
        The isomorphism from ``dom.head @ dom.tail.delay()`` to ``dom``, to
        be instantiated.

        Parameters:
            dom : The object it is the followed-by of.
        """

    @axiom
    def head_monoidality[
            X: Obj[C0], Y: Obj[C0], A: Obj[C0], B: Obj[C0], C: Obj[C0],
            U: Obj[C0], V: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y], unit: Var[C0, Unit[C0]],
            f: Hom[C1, A, B], g: Hom[C1, B, C], h: Hom[C1, U, V]
    ) -> Equation[tuple[C0, C0, C1, C1, C1]]:
        """ The head is a monoidal endofunctor. """
        return cls.Equation(*monoidality(
            lambda term: term.head, cls, x, y, unit, f, g, h))

    @axiom
    def tail_monoidality[
            X: Obj[C0], Y: Obj[C0], A: Obj[C0], B: Obj[C0], C: Obj[C0],
            U: Obj[C0], V: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y], unit: Var[C0, Unit[C0]],
            f: Hom[C1, A, B], g: Hom[C1, B, C], h: Hom[C1, U, V]
    ) -> Equation[tuple[C0, C0, C1, C1, C1]]:
        """ The tail is a monoidal endofunctor. """
        return cls.Equation(*monoidality(
            lambda term: term.tail, cls, x, y, unit, f, g, h))

    @axiom
    def head_idempotence[X: Obj[C0], A: Obj[C0], B: Obj[C0]](
            cls, x: Var[C0, X], f: Hom[C1, A, B]
    ) -> Equation[tuple[C0, C1]]:
        """ ``H∘H = H``: the head of a head is itself. """
        return cls.Equation(
            (x.head.head, f.head.head), (x.head, f.head))

    @axiom
    def tail_of_head[X: Obj[C0], A: Obj[C0], B: Obj[C0]](
            cls, unit: Var[C0, Unit[C0]], x: Var[C0, X], f: Hom[C1, A, B]
    ) -> Equation[tuple[C0, C1]]:
        """ ``T∘H = 1``: a head is over after its first step. """
        return cls.Equation(
            (x.head.tail, f.head.tail), (unit, cls.id(unit)))

    @axiom
    def head_of_delay[X: Obj[C0], A: Obj[C0], B: Obj[C0]](
            cls, unit: Var[C0, Unit[C0]], x: Var[C0, X], f: Hom[C1, A, B]
    ) -> Equation[tuple[C0, C1]]:
        """ ``H∘D = 1``: a delay does nothing at its first step. """
        return cls.Equation(
            (cls.id(x).delay().dom.head, f.delay().head),
            (unit, cls.id(unit)))

    @axiom
    def tail_of_delay[X: Obj[C0], A: Obj[C0], B: Obj[C0]](
            cls, x: Var[C0, X], f: Hom[C1, A, B]
    ) -> Equation[tuple[C0, C1]]:
        """ ``T∘D = Id``: after its first step, a delay is what it delays. """
        return cls.Equation(
            (cls.id(x).delay().dom.tail, f.delay().tail), (x, f))

    @axiom
    def followed_by_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]
    ) -> Equation[Hom[C1, Tensor[Head[A], Delay[C1, Tail[A]]], B]]:
        """ The followed-by is natural: a morphism is its head then tail. """
        return cls.Equation(
            f.head @ f.tail.delay() >> cls.followed_by(f.cod),
            cls.followed_by(f.dom) >> f)

    @axiom
    def followed_by_delay[X: Obj[C0]](
            cls, x: Var[C0, X]
    ) -> Equation[Hom[C1, Delay[C1, X], Delay[C1, X]]]:
        """
        The followed-by of a delay is its identity, its domain being the
        unit followed by the delay.
        """
        delay = cls.id(x).delay().dom
        return cls.Equation(cls.followed_by(delay), cls.id(delay))


class DaggerDataflowCategory[
        C0: ColouredMonoid, C1: DaggerDataflowCategory](
            DaggerMonoidalCategory[C0, C1], DataflowCategory[C0, C1]):
    """
    A dagger dataflow category is a :class:`DaggerMonoidalCategory` and a
    :class:`DataflowCategory` whose head and tail commute with the dagger,
    and whose followed-by is unitary, i.e. its dagger is its inverse.
    """
    @axiom
    def head_dagger[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, Head[B], Head[A]]]:
        """ The head commutes with the dagger. """
        return cls.Equation(f.head.dagger(), f.dagger().head)

    @axiom
    def tail_dagger[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, Tail[B], Tail[A]]]:
        """ The tail commutes with the dagger. """
        return cls.Equation(f.tail.dagger(), f.dagger().tail)

    @axiom
    def followed_by_unitarity[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[tuple[C1, C1]]:
        """ The dagger of the followed-by is its inverse, in both orders. """
        fby = cls.followed_by(x)
        return cls.Equation(
            (fby >> fby.dagger(), fby.dagger() >> fby),
            (cls.id(fby.dom), cls.id(x)))


class TracedCategory[
        C0: ColouredMonoid, C1: TracedCategory](FeedbackCategory[C0, C1]):
    """
    A traced category is a feedback category with the identity as delay plus
    the yanking axiom: its :meth:`feedback` is its :meth:`trace`, the partial
    trace of a morphism over some objects, and the trace of the swap of an
    object with itself is its identity, that of a braid its twist, see
    :meth:`yanking`, :meth:`BalancedTracedCategory.yanking` and
    :cite:t:`JoyalEtAl96`. The free diagrams of the :mod:`~discopy.feedback`
    package, whose wires carry a time step, are traced on their undelayed
    wires, the :class:`~discopy.feedback.Trace` bubble being the feedback over
    an undelayed memory.
    """
    @abstractmethod
    def trace(self, n: int | None = None, left: bool = False, *,
              dom: C0 | None = None, cod: C0 | None = None,
              mem: C0 | None = None) -> C1:
        """
        The trace of a morphism, to be instantiated in its positional form,
        over the last ``n`` objects or the first when ``left``: it takes the
        keyword form ``dom``, ``cod``, ``mem`` of :meth:`feedback` as well,
        see :meth:`FeedbackCategory.keyword_form`.

        Tracing no object at all is the identity, i.e. the vanishing axiom
        ``f.trace(0) == f``, see `nLab
        <https://ncatlab.org/nlab/show/traced+monoidal+category>`_.

        Parameters:
            n : The number of objects to trace over.
            left : Whether to trace the wires on the left or right.
            dom : The domain of the trace.
            cod : The codomain of the trace.
            mem : The object to trace over.
        """

    def feedback(
            self, n: int | None = None, left: bool = False, *,
            dom: C0 | None = None, cod: C0 | None = None,
            mem: C0 | None = None) -> C1:
        """
        The feedback of a traced category is its :meth:`trace` over the
        memory, whose delay is itself, in either form.
        """
        return self.trace(n, left, dom=dom, cod=cod, mem=mem)

    @classmethod
    def trace_boundary(
            cls, dom: C0, cod: C0, boxes: tuple, n: int = 1,
            left: bool = False) -> tuple[C0, C0, list, tuple, tuple]:
        """
        The boundary of the trace of ``n`` wires over a category with duals,
        i.e. of ``f: Γ @ M -> Δ @ M`` over ``M = M_1 @ ... @ M_n`` on the
        right, the cap of each ``M_i`` sitting outside that of ``M_i+1``,
        ``f`` inside them all, then the cups, the cup of ``M_i`` outside that
        of ``M_i+1``: on the left, ``f: M @ Γ -> M @ Δ`` with the adjoints
        on the left.

        Parameters:
            dom : The domain of the morphism to trace.
            cod : The codomain of the morphism to trace.
            boxes : The boxes of the morphism to trace.
            n : The number of wires to trace.
            left : Whether to trace the wires on the left or right.

        Returns:
            The untraced domain and codomain ``Γ`` and ``Δ``, the pair of
            adjoint legs of the cup and cap of each wire, the order of the
            wires from the outside in, and the boxes: the ``n`` caps
            outside in, the boxes of ``f``, then the ``n`` cups inside out.

        >>> from discopy.compact import Ty, Box, Cup, Cap, Diagram
        >>> x, y = Ty("x"), Ty("y")
        >>> f = Box("f", x @ y, x @ y)
        >>> dom, cod, legs, order, boxes = Diagram.trace_boundary(
        ...     f.dom, f.cod, (f, ))
        >>> assert dom == cod == x and legs == [(y, y.r)] and order == (0, )
        >>> assert boxes == (Cap(y, y.r), f, Cup(y, y.r))
        >>> *_, boxes = Diagram.trace_boundary(f.dom, f.cod, (f, ), 2, True)
        >>> assert boxes == (
        ...     Cap(y.r, y), Cap(x.r, x), f, Cup(x.r, x), Cup(y.r, y))
        >>> assert Diagram.trace_boundary(f.dom, f.cod, (f, ), 0) == (
        ...     f.dom, f.cod, [], (), (f, ))
        """
        dom, cod, traced = (dom[n:], cod[n:], dom[:n]) if left\
            else (dom[:len(dom) - n], cod[:len(cod) - n], dom[len(dom) - n:])
        legs = [(traced[i:i + 1].r, traced[i:i + 1]) if left
                else (traced[i:i + 1], traced[i:i + 1].r) for i in range(n)]
        order = tuple(reversed(range(n))) if left else tuple(range(n))
        boxes = tuple(cls.Cap(*legs[i]) for i in order) + boxes\
            + tuple(cls.Cup(*legs[i]) for i in order[::-1])
        return dom, cod, legs, order, boxes

    @axiom
    def yanking[X: Atom[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, X, X]]:
        """
        Tracing the swap of an object with itself gives its identity, on
        either side, the yanking axiom of a symmetric traced category: on a
        compact category it is Reidemeister move 1 for either trace. A
        braided one states it with its twist, see
        :meth:`BalancedTracedCategory.yanking`, and a planar one, which has no
        swap, declares it inapplicable.
        """
        # pylint: disable-next=no-member  # stated where there is a swap
        swap = cls.swap(x, x)
        return cls.Equation(
            swap.trace(mem=x, left=True),
            cls.id(x),
            swap.trace(mem=x))

    @axiom
    def trace_vanishing[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B], unit: Var[C0, Unit[C0]]
    ) -> Equation[Hom[C1, A, B]]:
        """ Vanishing of a trace over the unit, on either side. """
        return cls.Equation(
            f.trace(dom=f.dom, cod=f.cod, mem=unit, left=True), f,
            f.trace(dom=f.dom, cod=f.cod, mem=unit))

    @axiom
    def trace_iteration_left[Γ: Obj[C0], Δ: Obj[C0], M: Obj[C0], N: Obj[C0]](
            cls, f: Hom[C1, Tensor[M, N, Γ], Tensor[M, N, Δ]],
            dom: Var[C0, Γ], cod: Var[C0, Δ], m: Var[C0, M], n: Var[C0, N]
    ) -> Equation[Hom[C1, Γ, Δ]]:
        """ The left trace of a tensor is that of each factor, the first
        first. """
        return cls.Equation(
            f.trace(dom=dom, cod=cod, mem=m @ n, left=True),
            f.trace(dom=n @ dom, cod=n @ cod, mem=m, left=True).trace(
                dom=dom, cod=cod, mem=n, left=True))

    @axiom
    def trace_iteration_right[
            Γ: Obj[C0], Δ: Obj[C0], M: Obj[C0], N: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, M, N], Tensor[Δ, M, N]],
            dom: Var[C0, Γ], cod: Var[C0, Δ], m: Var[C0, M], n: Var[C0, N]
    ) -> Equation[Hom[C1, Γ, Δ]]:
        """ The right trace of a tensor is that of each factor, the last
        first. """
        return cls.Equation(
            f.trace(dom=dom, cod=cod, mem=m @ n),
            f.trace(dom=dom @ m, cod=cod @ m, mem=n).trace(
                dom=dom, cod=cod, mem=m))

    @axiom
    def trace_superposing_left[
            Γ: Obj[C0], Δ: Obj[C0], X: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[M, Γ], Tensor[M, Δ]], x: Var[C0, X],
            dom: Var[C0, Γ], cod: Var[C0, Δ], mem: Var[C0, M]
    ) -> Equation[Hom[C1, Tensor[Γ, X], Tensor[Δ, X]]]:
        """ The left trace is natural with respect to the tensor. """
        return cls.Equation(
            (f @ x).trace(dom=dom @ x, cod=cod @ x, mem=mem, left=True),
            f.trace(dom=dom, cod=cod, mem=mem, left=True) @ x)

    @axiom
    def trace_superposing_right[
            Γ: Obj[C0], Δ: Obj[C0], X: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, M], Tensor[Δ, M]], x: Var[C0, X],
            dom: Var[C0, Γ], cod: Var[C0, Δ], mem: Var[C0, M]
    ) -> Equation[Hom[C1, Tensor[X, Γ], Tensor[X, Δ]]]:
        """ The right trace is natural with respect to the tensor. """
        return cls.Equation(
            (x @ f).trace(dom=x @ dom, cod=x @ cod, mem=mem),
            x @ f.trace(dom=dom, cod=cod, mem=mem))

    @axiom
    def trace_naturality_left[
            M: Atom[C0], X: Obj[C0], Γ: Obj[C0], Δ: Obj[C0]](
            cls, mem: Var[C0, Tensor[M, X]],
            f: Hom[C1, Tensor[M, X, Δ], Tensor[M, X, Γ]], g: Hom[C1, Γ, Δ]
    ) -> Equation[Hom[C1, Γ, Δ]]:
        """ The left trace is natural in its domain and codomain. """
        return cls.Equation(
            (mem @ g >> f >> mem @ g).trace(
                dom=g.dom, cod=g.cod, mem=mem, left=True),
            g >> f.trace(dom=g.cod, cod=g.dom, mem=mem, left=True) >> g)

    @axiom
    def trace_naturality_right[
            M: Atom[C0], X: Obj[C0], Γ: Obj[C0], Δ: Obj[C0]](
            cls, mem: Var[C0, Tensor[M, X]],
            f: Hom[C1, Tensor[Δ, M, X], Tensor[Γ, M, X]], g: Hom[C1, Γ, Δ]
    ) -> Equation[Hom[C1, Γ, Δ]]:
        """ The right trace is natural in its domain and codomain. """
        return cls.Equation(
            (g @ mem >> f >> g @ mem).trace(dom=g.dom, cod=g.cod, mem=mem),
            g >> f.trace(dom=g.cod, cod=g.dom, mem=mem) >> g)

    @axiom
    def trace_dinaturality_left[
            M: Atom[C0], N: Atom[C0], S: Obj[C0], T: Obj[C0], Γ: Obj[C0],
            Δ: Obj[C0]](
            cls, f: Hom[C1, Tensor[M, S, Γ], Tensor[N, T, Δ]],
            g: Hom[C1, Tensor[N, T], Tensor[M, S]],
            dom: Var[C0, Γ], cod: Var[C0, Δ]
    ) -> Equation[Hom[C1, Γ, Δ]]:
        """ A morphism slides around a left trace. """
        return cls.Equation(
            (f >> g @ cod).trace(dom=dom, cod=cod, mem=g.cod, left=True),
            (g @ dom >> f).trace(dom=dom, cod=cod, mem=g.dom, left=True))

    @axiom
    def trace_dinaturality_right[
            M: Atom[C0], N: Atom[C0], S: Obj[C0], T: Obj[C0], Γ: Obj[C0],
            Δ: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, M, S], Tensor[Δ, N, T]],
            g: Hom[C1, Tensor[N, T], Tensor[M, S]],
            dom: Var[C0, Γ], cod: Var[C0, Δ]
    ) -> Equation[Hom[C1, Γ, Δ]]:
        """ A morphism slides around a right trace. """
        return cls.Equation(
            (f >> cod @ g).trace(dom=dom, cod=cod, mem=g.cod),
            (dom @ g >> f).trace(dom=dom, cod=cod, mem=g.dom))

    @rule
    def trace_left[Γ: Obj[C0], Δ: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[M, Γ], Tensor[M, Δ]], mem: Var[C0, M]
    ) -> Hom[C1, Γ, Δ]:
        """ The trace of a memory on the left. """
        return f.trace(mem=mem, left=True)

    @rule
    def trace_right[Γ: Obj[C0], Δ: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, M], Tensor[Δ, M]], mem: Var[C0, M]
    ) -> Hom[C1, Γ, Δ]:
        """ The trace of a memory on the right. """
        return f.trace(mem=mem)


class SpacialTracedCategory[
        C0: ColouredMonoid, C1: SpacialTracedCategory](
            SpacialCategory[C0, C1], TracedCategory[C0, C1]):
    """
    A spacial traced category is a :class:`SpacialCategory` and a
    :class:`TracedCategory` whose left and right traces agree on scalars,
    the spherical axiom, see :cite:t:`Selinger10`: its diagrams are planar
    traced diagrams up to isomorphism rather than planar isotopy, a loop
    going round the back of the sphere from one side to the other. Every
    :class:`BalancedTracedCategory` is one.

    Example
    -------
    >>> from discopy.feedback.symmetric import Ty, Box, Diagram
    >>> f = Box("f", Ty("x"), Ty("x"))
    >>> assert Diagram.spherical(f=f)
    """
    @axiom
    def spherical[A: Obj[C0]](
            cls, f: Hom[C1, A, A]) -> Equation[Hom[C1, Unit[C0], Unit[C0]]]:
        """ The left trace of an endomorphism is its right trace. """
        return cls.Equation(
            f.trace(mem=f.dom, left=True),
            f.trace(mem=f.dom))


class ResiduatedMonoid[C0, C1: ResiduatedMonoid](ColouredMonoid[C0, C1]):
    """
    A monoid is residuated when it comes with methods ``over`` and ``under``
    with syntactic sugar ``<<`` and ``>>``.
    """
    @abstractmethod
    def over(self, other: C1) -> C1:
        """ The right-to-left exponential object ``self`` to the ``other``. """

    @abstractmethod
    def under(self, other: C1) -> C1:
        """ The left-to-right exponential object ``self`` to the ``other``. """

    def __lshift__(self, other):
        return self.over(other)

    def __rshift__(self, other):
        return other.under(self)


class ClosedMonoidalCategory[
        C0: ResiduatedMonoid, C1: ClosedMonoidalCategory](
            MonoidalCategory[C0, C1]):
    """
    A closed monoidal category, also called biclosed, is a
    :class:`MonoidalCategory` with methods :code:`ev` and :code:`curry` for the
    evaluation and currying of morphisms.

    We also assume the type for objects comes with methods for left and right
    exponentials :code`x << y` and :code`x >> y`.
    """
    @classmethod
    @abstractmethod
    def ev(cls, base: C0, exponent: C0, left: bool = True) -> C1:
        """
        The evaluation of an exponential type, to be instantiated.

        Parameters:
            base : The base of the exponential type.
            exponent : The exponent of the exponential type.
            left : Whether to take the left or right evaluation.
        """

    def __init_subclass__(cls, **kwargs):
        super().__init_subclass__(**kwargs)
        if "curry" in vars(cls):
            curry = ClosedMonoidalCategory.exponent_form(vars(cls)["curry"])
            cls.curry = curry  # ty: ignore[invalid-assignment]

    @abstractmethod
    def curry(self: C1, n: int | None = None, left: bool = True, *,
              dom: C0 | None = None, exponent: C0 | None = None) -> C1:
        """
        The currying of a morphism, to be instantiated in its positional
        form, over the last ``n`` objects of its domain, the first when not
        ``left``: it takes the keyword form ``dom``, ``exponent`` as well,
        the domain of the result and the object curried, see
        :meth:`exponent_form`.

        Parameters:
            n : The number of objects to curry.
            left : Whether to curry on the left or right.
            dom : The domain of the result.
            exponent : The object to curry.
        """

    @staticmethod
    def exponent_form(curry: Callable) -> Callable:
        """
        A method in the positional form ``(n, left)``, e.g. a curry, that
        takes the keyword form ``dom``, ``exponent`` as well, the two forms
        exclusive: the exponent is passed on as its size, that of a
        memory, see :meth:`FeedbackCategory.memory_size`, and the domain is
        checked on the result. A method that takes ``exponent`` already is
        returned as it is.

        Parameters:
            curry : The method in its positional form.

        Example
        -------
        >>> from discopy.closed.monoidal import Ty, Box
        >>> x, y, z = map(Ty, "xyz")
        >>> f = Box("f", x @ y, z)
        >>> assert f.curry(exponent=y) == f.curry() == f.curry(dom=x)
        >>> f.curry(dom=y)
        Traceback (most recent call last):
            ...
        discopy.utils.AxiomError: Cannot curry f with y.
        """
        if "exponent" in signature(curry).parameters:
            return curry

        @wraps(curry)
        def method(self, n: int | None = None, left: bool = True, *,
                   dom=None, exponent=None):
            if n is not None and (dom, exponent) != (None, None):
                raise TypeError(messages.CURRY_FORMS)
            if (dom, exponent) == (None, None):
                return curry(self, 1 if n is None else n, left)
            cast = type(self.dom).cast
            if exponent is None:
                size = len(self.dom) - len(cast(dom))
                exponent = self.dom[len(self.dom) - size:] if left\
                    else self.dom[:size]
            memory_size = getattr(
                type(self), "memory_size", FeedbackCategory.memory_size)
            result = curry(self, memory_size(self, cast(exponent)), left)
            if dom is not None and result.dom != cast(dom):
                raise AxiomError(messages.NOT_CURRIABLE.format(self, dom))
            return result
        method.__signature__ = signature(method, follow_wrapped=False)
        return method

    def base_and_exponent(self, n: int, left: bool) -> tuple[C0, C0]:
        """
        The base and exponent that :meth:`uncurry` evaluates, read off the
        exponential object in the codomain.

        Parameters:
            n : The number of objects to uncurry.
            left : Whether to uncurry on the left or right.
        """
        # pylint: disable=unused-argument  # the exponential says the side
        if not self.cod.is_exp:
            raise ValueError(messages.NOT_EXPONENTIAL.format(self, self.cod))
        base, exponent = self.cod.base, self.cod.exponent
        if n < len(exponent):
            raise ValueError(messages.NOT_UNCURRIABLE.format(
                n, len(exponent), self.cod))
        return base, exponent

    def uncurry(self: C1, n: int = 1, left: bool = True) -> C1:
        """
        Uncurry a morphism by composing it with :meth:`ev`, assuming its
        codomain is an exponential object. If the exponent has less than
        ``n`` objects, we uncurry the remaining ones in turn.

        Parameters:
            n : The number of objects to uncurry.
            left : Whether to uncurry on the left or right.
        """
        if n < 0:
            raise ValueError(messages.NOT_SPLITTABLE.format(n, self.cod))
        if not n:
            return self
        base, exponent = self.base_and_exponent(n, left)
        result = self @ exponent >> self.ev(base, exponent, True) if left\
            else exponent @ self >> self.ev(base, exponent, False)
        return result.uncurry(n - len(exponent), left)

    @axiom
    def currying_left[Γ: Obj[C0], X: Atom[C0], E: Atom[C0]](
            cls, f: Hom[C1, Tensor[Γ, E], X], dom: Var[C0, Γ],
            exponent: Var[C0, E]) -> Equation[Hom[C1, Tensor[Γ, E], X]]:
        """ Left currying followed by evaluation. """
        return cls.Equation(
            f.curry(dom=dom, exponent=exponent).uncurry(), f)

    @axiom
    def currying_right[Γ: Obj[C0], X: Atom[C0], E: Atom[C0]](
            cls, f: Hom[C1, Tensor[E, Γ], X], dom: Var[C0, Γ],
            exponent: Var[C0, E]) -> Equation[Hom[C1, Tensor[E, Γ], X]]:
        """ Right currying followed by evaluation. """
        return cls.Equation(f.curry(
            dom=dom, exponent=exponent, left=False).uncurry(left=False), f)

    @axiom
    def currying_eta_left[Y: Obj[C0], E: Obj[C0]](
            cls, base: Var[C0, Y], exponent: Var[C0, E]
    ) -> Equation[Hom[C1, Over[Y, E], Over[Y, E]]]:
        """ The left currying of the left evaluation is the identity. """
        return cls.Equation(
            cls.ev(base, exponent).curry(
                dom=base << exponent, exponent=exponent),
            cls.id(base << exponent))

    @axiom
    def currying_eta_right[Y: Obj[C0], E: Obj[C0]](
            cls, base: Var[C0, Y], exponent: Var[C0, E]
    ) -> Equation[Hom[C1, Under[E, Y], Under[E, Y]]]:
        """ The right currying of the right evaluation is the identity. """
        return cls.Equation(
            cls.ev(base, exponent, left=False).curry(
                dom=exponent >> base, exponent=exponent, left=False),
            cls.id(exponent >> base))

    @axiom
    def currying_naturality_left[
            Γ: Obj[C0], Δ: Obj[C0], E: Obj[C0], Z: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, E], Z], g: Hom[C1, Δ, Γ],
            exponent: Var[C0, E]) -> Equation[Hom[C1, Δ, Over[Z, E]]]:
        """ Left currying is natural in the context. """
        return cls.Equation(
            (g @ exponent >> f).curry(dom=g.dom, exponent=exponent),
            g >> f.curry(dom=g.cod, exponent=exponent))

    @axiom
    def currying_naturality_right[
            Γ: Obj[C0], Δ: Obj[C0], E: Obj[C0], Z: Obj[C0]](
            cls, f: Hom[C1, Tensor[E, Γ], Z], g: Hom[C1, Δ, Γ],
            exponent: Var[C0, E]) -> Equation[Hom[C1, Δ, Under[E, Z]]]:
        """ Right currying is natural in the context. """
        return cls.Equation(
            (exponent @ g >> f).curry(
                dom=g.dom, exponent=exponent, left=False),
            g >> f.curry(dom=g.cod, exponent=exponent, left=False))

    @rule
    def curry_left[Γ: Obj[C0], E: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, E], B], exponent: Var[C0, E]
    ) -> Hom[C1, Γ, Over[B, E]]:
        """ The currying of an exponent on the left, ``Γ -> B << E``. """
        return f.curry(exponent=exponent)

    @rule
    def curry_right[Γ: Obj[C0], E: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, Tensor[E, Γ], B], exponent: Var[C0, E]
    ) -> Hom[C1, Γ, Under[E, B]]:
        """ The currying of an exponent on the right, ``Γ -> E >> B``. """
        return f.curry(exponent=exponent, left=False)

    @rule
    def ev_left[B: Obj[C0], E: Obj[C0]](
            cls, base: Var[C0, B], exponent: Var[C0, E]
    ) -> Hom[C1, Tensor[Over[B, E], E], B]:
        """ The evaluation on the left, ``(B << E) @ E -> B``. """
        return cls.ev(base, exponent)

    @rule
    def ev_right[B: Obj[C0], E: Obj[C0]](
            cls, base: Var[C0, B], exponent: Var[C0, E]
    ) -> Hom[C1, Tensor[E, Under[E, B]], B]:
        """ The evaluation on the right, ``E @ (E >> B) -> B``. """
        return cls.ev(base, exponent, left=False)


class ComonadCategory[C0, C1: ComonadCategory](Category[C0, C1]):
    """
    A comonad category is a :class:`Category` with a comonad :meth:`bang`,
    with counit :meth:`dereliction` ``!x -> x`` and comultiplication
    :meth:`digging` ``!x -> !!x``: the part of a :class:`LinearCategory`
    that needs no tensor. :mod:`~discopy.linear.cat` is the free one.
    """
    @abstractmethod
    def bang(self: C1) -> C1:
        """ The bang of a morphism, to be instantiated. """

    @classmethod
    @abstractmethod
    def dereliction(cls, x: C0) -> C1:
        """
        The counit ``!x -> x`` of the bang, to be instantiated.

        Parameters:
            x : The object.
        """

    @classmethod
    @abstractmethod
    def digging(cls, x: C0) -> C1:
        """
        The comultiplication ``!x -> !!x`` of the bang, to be instantiated.

        Parameters:
            x : The object.
        """

    @classmethod
    def banged(cls, x: C0) -> C0:
        """ The bang of an object, read off the bang of its identity. """
        return cls.id(x).bang().dom

    @axiom
    def bang_identity[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Bang[C1, X], Bang[C1, X]]]:
        """ The bang of an identity is the identity. """
        return cls.Equation(cls.id(x).bang(), cls.id(cls.banged(x)))

    @axiom
    def bang_composition[A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[Hom[C1, Bang[C1, A], Bang[C1, C]]]:
        """ The bang of a composition is the composition of the bangs. """
        return cls.Equation(
            f.then(g).bang(), f.bang().then(g.bang()))

    @axiom
    def dereliction_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, Bang[C1, A], B]]:
        """ The dereliction is natural. """
        return cls.Equation(
            f.bang() >> cls.dereliction(f.cod), cls.dereliction(f.dom) >> f)

    @axiom
    def digging_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]
    ) -> Equation[Hom[C1, Bang[C1, A], Bang[C1, Bang[C1, B]]]]:
        """ The digging is natural. """
        return cls.Equation(
            f.bang() >> cls.digging(f.cod),
            cls.digging(f.dom) >> f.bang().bang())

    @axiom
    def comonad_counit[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Bang[C1, X], Bang[C1, X]]]:
        """ Digging then derelicting either bang is the identity. """
        digging, banged = cls.digging(x), cls.banged(x)
        return cls.Equation(
            digging >> cls.dereliction(banged), cls.id(banged),
            digging >> cls.dereliction(x).bang())

    @axiom
    def comonad_coassociativity[X: Obj[C0]](
            cls, x: Var[C0, X]
    ) -> Equation[Hom[C1, Bang[C1, X], Bang[C1, Bang[C1, Bang[C1, X]]]]]:
        """ Digging twice is digging either bang. """
        digging = cls.digging(x)
        return cls.Equation(
            digging >> cls.digging(cls.banged(x)), digging >> digging.bang())


class LinearCategory[
        C0: ColouredMonoid, C1: LinearCategory](
            MonoidalCategory[C0, C1], ComonadCategory[C0, C1]):
    """
    A linear category is a :class:`MonoidalCategory` with a linear exponential
    comonad :meth:`bang`, see :cite:t:`Bierman95`, here with neither symmetry
    nor closure, which none of its laws uses: a banged object is exchanged
    with any other, the rule of the Lambek calculus with a relevant modality
    !L* of :cite:t:`KanovichEtAl16`. :mod:`~discopy.linear.monoidal` is the
    free one.

    * ``!`` is a comonad, see :class:`ComonadCategory`,
    * it is lax monoidal, with :meth:`laxator` ``!x @ !y -> !(x @ y)`` and
      ``Ty() -> !Ty()``, the dereliction and the digging monoidal,
    * each ``!x`` is a comonoid, with :meth:`contraction` ``!x -> !x @ !x``
      and :meth:`weakening` ``!x -> Ty()``, natural and morphisms of
      coalgebras, the digging a morphism of comonoids,
    * the :meth:`exchange` ``!x @ y -> y @ !x`` is invertible, natural and
      satisfies the hexagon: ``!x`` is central, which replaces the symmetry,
      and the comonoid is cocommutative through it.

    The promotion of !L*, from ``!x -> y`` to ``!x -> !y``, is derived: the
    digging, then the bang of the arrow.
    """
    @classmethod
    @abstractmethod
    def contraction(cls, x: C0) -> C1:
        """
        The copy ``!x -> !x @ !x`` of a banged object, to be instantiated.

        Parameters:
            x : The object.
        """

    @classmethod
    @abstractmethod
    def weakening(cls, x: C0) -> C1:
        """
        The discard ``!x -> Ty()`` of a banged object, to be instantiated.

        Parameters:
            x : The object.
        """

    @classmethod
    @abstractmethod
    def exchange(cls, x: C0, y: C0, is_dagger: bool = False) -> C1:
        """
        The exchange ``!x @ y -> y @ !x`` of a banged object with another,
        its inverse ``y @ !x -> !x @ y`` when ``is_dagger``, to be
        instantiated.

        Parameters:
            x : The object that is banged.
            y : The object it is exchanged with.
            is_dagger : Whether to take the inverse.
        """

    @classmethod
    @abstractmethod
    def laxator(cls, x: C0 | None = None, y: C0 | None = None) -> C1:
        """
        The laxator ``!x @ !y -> !(x @ y)`` of the bang, or its unit
        ``Ty() -> !Ty()`` when given no object, to be instantiated.

        Parameters:
            x : The object on the left.
            y : The object on the right.
        """

    @axiom
    def laxator_naturality[
            A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, A], Bang[C1, C]],
                      Bang[C1, Tensor[B, D]]]]:
        """ The laxator is natural. """
        return cls.Equation(
            f.bang() @ g.bang() >> cls.laxator(f.cod, g.cod),
            cls.laxator(f.dom, g.dom) >> (f @ g).bang())

    @axiom
    def laxator_associativity[X: Obj[C0], Y: Obj[C0], Z: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y], z: Var[C0, Z]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], Bang[C1, Y], Bang[C1, Z]],
                      Bang[C1, Tensor[X, Y, Z]]]]:
        """ The laxator is associative. """
        return cls.Equation(
            cls.laxator(x, y) @ cls.banged(z) >> cls.laxator(x @ y, z),
            cls.banged(x) @ cls.laxator(y, z) >> cls.laxator(x, y @ z))

    @axiom
    def laxator_unitality[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Bang[C1, X], Bang[C1, X]]]:
        """ The laxator is unital on either side. """
        unit, banged = cls.laxator(), cls.banged(x)
        return cls.Equation(
            unit @ banged >> cls.laxator(x[:0], x), cls.id(banged),
            banged @ unit >> cls.laxator(x, x[:0]))

    @axiom
    def dereliction_monoidality[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], Bang[C1, Y]], Tensor[X, Y]]]:
        """ The dereliction is monoidal. """
        return cls.Equation(
            cls.laxator(x, y) >> cls.dereliction(x @ y),
            cls.dereliction(x) @ cls.dereliction(y))

    @axiom
    def dereliction_unit[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Unit[C0], Unit[C0]]]:
        """ The dereliction is monoidal on the unit. """
        return cls.Equation(
            cls.laxator() >> cls.dereliction(x[:0]), cls.id(x[:0]))

    @axiom
    def digging_monoidality[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], Bang[C1, Y]],
                      Bang[C1, Bang[C1, Tensor[X, Y]]]]]:
        """ The digging is monoidal. """
        laxator = cls.laxator(x, y)
        return cls.Equation(
            laxator >> cls.digging(x @ y),
            cls.digging(x) @ cls.digging(y)
            >> cls.laxator(cls.banged(x), cls.banged(y)) >> laxator.bang())

    @axiom
    def digging_unit[X: Obj[C0]](
            cls, x: Var[C0, X]
    ) -> Equation[Hom[C1, Unit[C0], Bang[C1, Bang[C1, Unit[C0]]]]]:
        """ The digging is monoidal on the unit. """
        unit = cls.laxator()
        return cls.Equation(
            unit >> cls.digging(x[:0]), unit >> unit.bang())

    @axiom
    def contraction_coassociativity[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[
                C1, Bang[C1, X],
                Tensor[Bang[C1, X], Bang[C1, X], Bang[C1, X]]]]:
        """ Copying either of two copies gives the same three copies. """
        contraction, banged = cls.contraction(x), cls.banged(x)
        return cls.Equation(
            contraction >> contraction @ banged,
            contraction >> banged @ contraction)

    @axiom
    def contraction_counitality[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Bang[C1, X], Bang[C1, X]]]:
        """ Weakening either of two copies leaves the banged object. """
        contraction, banged = cls.contraction(x), cls.banged(x)
        weakening = cls.weakening(x)
        return cls.Equation(
            contraction >> weakening @ banged, cls.id(banged),
            contraction >> banged @ weakening)

    @axiom
    def contraction_cocommutativity[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[
                C1, Bang[C1, X], Tensor[Bang[C1, X], Bang[C1, X]]]]:
        """ The two copies are interchangeable, through the exchange. """
        contraction = cls.contraction(x)
        return cls.Equation(
            contraction >> cls.exchange(x, cls.banged(x)), contraction)

    @axiom
    def contraction_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]
    ) -> Equation[Hom[C1, Bang[C1, A], Tensor[Bang[C1, B], Bang[C1, B]]]]:
        """ The contraction is natural. """
        return cls.Equation(
            f.bang() >> cls.contraction(f.cod),
            cls.contraction(f.dom) >> f.bang() @ f.bang())

    @axiom
    def weakening_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, Bang[C1, A], Unit[C0]]]:
        """ The weakening is natural. """
        return cls.Equation(
            f.bang() >> cls.weakening(f.cod), cls.weakening(f.dom))

    @axiom
    def contraction_coalgebra[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[
                C1, Bang[C1, X], Bang[C1, Tensor[Bang[C1, X], Bang[C1, X]]]]]:
        """ The contraction is a morphism of coalgebras. """
        digging, banged = cls.digging(x), cls.banged(x)
        return cls.Equation(
            cls.contraction(x) >> digging @ digging
            >> cls.laxator(banged, banged),
            digging >> cls.contraction(x).bang())

    @axiom
    def weakening_coalgebra[X: Obj[C0]](
            cls, x: Var[C0, X]
    ) -> Equation[Hom[C1, Bang[C1, X], Bang[C1, Unit[C0]]]]:
        """ The weakening is a morphism of coalgebras. """
        return cls.Equation(
            cls.weakening(x) >> cls.laxator(),
            cls.digging(x) >> cls.weakening(x).bang())

    @axiom
    def digging_comonoid[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[
                C1, Bang[C1, X],
                Tensor[Bang[C1, Bang[C1, X]], Bang[C1, Bang[C1, X]]]]]:
        """ The digging is a morphism of comonoids, for the contraction. """
        digging = cls.digging(x)
        return cls.Equation(
            digging >> cls.contraction(cls.banged(x)),
            cls.contraction(x) >> digging @ digging)

    @axiom
    def digging_weakening[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Bang[C1, X], Unit[C0]]]:
        """ The digging is a morphism of comonoids, for the weakening. """
        return cls.Equation(
            cls.digging(x) >> cls.weakening(cls.banged(x)),
            cls.weakening(x))

    @axiom
    def exchange_inverse[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], Y], Tensor[Bang[C1, X], Y]]]:
        """ Exchanging back and forth is the identity. """
        exchange = cls.exchange(x, y)
        return cls.Equation(
            exchange >> cls.exchange(x, y, is_dagger=True),
            cls.id(exchange.dom))

    @axiom
    def exchange_inverse_dagger[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Y, Bang[C1, X]], Tensor[Y, Bang[C1, X]]]]:
        """ Exchanging forth and back is the identity. """
        inverse = cls.exchange(x, y, is_dagger=True)
        return cls.Equation(
            inverse >> cls.exchange(x, y), cls.id(inverse.dom))

    @axiom
    def exchange_naturality[X: Obj[C0], A: Obj[C0], B: Obj[C0]](
            cls, x: Var[C0, X], f: Hom[C1, A, B]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], A], Tensor[B, Bang[C1, X]]]]:
        """ The exchange is natural in the object it is exchanged with. """
        banged = cls.banged(x)
        return cls.Equation(
            cls.exchange(x, f.dom) >> f @ banged,
            banged @ f >> cls.exchange(x, f.cod))

    @axiom
    def exchange_naturality_bang[A: Obj[C0], B: Obj[C0], Y: Obj[C0]](
            cls, f: Hom[C1, A, B], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, A], Y], Tensor[Y, Bang[C1, B]]]]:
        """ The exchange is natural in the banged object. """
        return cls.Equation(
            f.bang() @ y >> cls.exchange(f.cod, y),
            cls.exchange(f.dom, y) >> y @ f.bang())

    @axiom
    def exchange_hexagon[X: Obj[C0], Y: Obj[C0], Z: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y], z: Var[C0, Z]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], Y, Z],
                      Tensor[Y, Z, Bang[C1, X]]]]:
        """ Exchanging past a tensor is exchanging past each factor. """
        return cls.Equation(
            cls.exchange(x, y @ z),
            cls.exchange(x, y) @ z >> y @ cls.exchange(x, z))

    @axiom
    def exchange_unit[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Bang[C1, X], Bang[C1, X]]]:
        """ Exchanging past the unit is the identity. """
        return cls.Equation(
            cls.exchange(x, x[:0]), cls.id(cls.banged(x)))


class Pregroup[C0, C1: Pregroup](ResiduatedMonoid[C0, C1]):
    """
    A pregroup is a residuated monoid where the left and right exponentials are
    given by tensoring with the chosen left and right duals for each object.
    """
    l: C1
    r: C1

    def is_adjoint(self: C1, other: C1) -> bool:
        """
        Whether ``other`` is an adjoint of ``self``, on either side.

        Parameters:
            other : The alleged left or right adjoint.

        >>> from discopy.rigid import Ty
        >>> x = Ty("x")
        >>> assert x.is_adjoint(x.l) and x.is_adjoint(x.r)
        >>> assert not x.is_adjoint(x)
        """
        return self.r == other or self == other.r

    def assert_isadjoint(self: C1, other: C1):
        """
        Raise ``AxiomError`` unless ``other`` is the right adjoint of
        ``self``, with a hint when it is the left one.

        Parameters:
            other : The alleged right adjoint.
        """
        if not self.is_adjoint(other):
            raise AxiomError(messages.NOT_ADJOINT.format(self, other))
        if self.r != other:
            raise AxiomError(messages.NOT_RIGID_ADJOINT.format(self, other))

    def over(self, other: C1) -> C1:
        return self @ other.l

    def under(self, other: C1) -> C1:
        return other.r @ self


class RigidCategory[C0: Pregroup, C1: RigidCategory](
        ClosedMonoidalCategory[C0, C1]):
    """
    A rigid category is a :class:`ClosedMonoidalCategory` with a
    :class:`Pregroup` as object type and methods for :code:`cups` and
    :code:`caps`.
    """
    @classmethod
    @abstractmethod
    def cups(cls, left: C0, right: C0) -> C1:
        """
        The cups witnessing :code:`right` as the adjoint of :code:`left`.

        Parameters:
            left : The left-hand side of the cups.
            right : Its adjoint, i.e. the right-hand side of the cups.
        """

    @classmethod
    @abstractmethod
    def caps(cls, left: C0, right: C0) -> C1:
        """
        The caps witnessing :code:`right` as the adjoint of :code:`left`.

        Parameters:
            left : The left-hand side of the caps.
            right : Its adjoint, i.e. the right-hand side of the caps.
        """

    @classmethod
    def ev(cls, base: C0, exponent: C0, left: bool = True) -> C1:
        """
        The evaluation of a rigid morphism is obtained using cups.

        Parameters:
            base : The base of the exponential type.
            exponent : The exponent of the exponential type.
            left : Whether to take the left or right evaluation.
        """
        return base @ cls.cups(exponent.l, exponent) if left\
            else cls.cups(exponent, exponent.r) @ base

    def curry(self: C1, n: int = 1, left: bool = True) -> C1:
        """
        The curry of a rigid morphism is obtained using caps.

        Parameters:
            n : The number of objects to curry.
            left : Whether to curry on the left or right.
        """
        if n < 0 or n > len(self.dom):
            raise ValueError(messages.NOT_SPLITTABLE.format(n, self.dom))
        if not n:
            return self
        if left:
            base, exponent = self.dom[:-n], self.dom[-n:]
            return base @ self.caps(exponent, exponent.l) >> self @ exponent.l
        base, exponent = self.dom[n:], self.dom[:n]
        return self.caps(exponent.r, exponent) @ base >> exponent.r @ self

    def base_and_exponent(self, n: int, left: bool) -> tuple[C0, C0]:
        """
        Contrary to :meth:`ClosedMonoidalCategory.base_and_exponent`, a
        pregroup has no exponential object to read the exponent off the
        codomain: it is the ``n`` objects at the end resp. the start of the
        codomain, dualised.

        Parameters:
            n : The number of objects to uncurry.
            left : Whether to uncurry on the left or right.
        """
        if n > len(self.cod):
            raise ValueError(messages.NOT_SPLITTABLE.format(n, self.cod))
        return (self.cod[:-n], self.cod[-n:].r) if left\
            else (self.cod[n:], self.cod[:n].l)

    def transpose(self, left: bool = False) -> C1:
        """
        The transpose of a morphism, i.e. its composition with cups and caps.

        Parameters:
            left : Whether to transpose left or right.

        Example
        -------
        >>> from discopy.monoidal import Equation
        >>> from discopy.rigid import Ty, Box
        >>> x, y = map(Ty, "xy")
        >>> f = Box("f", x, y)
        >>> Equation(f.transpose(left=True), f, f.transpose(),
        ...     symbols=("$\\\\mapsfrom$", "$\\\\mapsto$")).draw(
        ...         figsize=(8, 3), doctest="docs/_static/rigid/transpose.svg")

        .. image:: /_static/rigid/transpose.svg
        """
        if left:
            return self.cod.l @ self.caps(self.dom, self.dom.l)\
                >> self.cod.l @ self @ self.dom.l\
                >> self.cups(self.cod.l, self.cod) @ self.dom.l
        return self.caps(self.dom.r, self.dom) @ self.cod.r\
            >> self.dom.r @ self @ self.cod.r\
            >> self.dom.r @ self.cups(self.cod, self.cod.r)

    @axiom
    def snake_equations[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, X, X]]:
        """ The two snake equations. """
        snake_r = x @ cls.caps(x.r, x) >> cls.cups(x, x.r) @ x
        snake_l = cls.caps(x, x.l) @ x >> x @ cls.cups(x.l, x)
        return cls.Equation(snake_r, cls.id(x), snake_l)

    @axiom
    def caps_coherence[M: Atom[C0], N: Atom[C0], X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, Tensor[M, X]], y: Var[C0, Tensor[N, Y]]
    ) -> Equation[Hom[
            C1, Unit[C0], Tensor[M, X, N, Y, L[Tensor[M, X, N, Y]]]]]:
        """ Monoidal coherence of caps. """
        return cls.Equation(
            cls.caps(x @ y, (x @ y).l),
            cls.caps(x, x.l) >> x @ cls.caps(y, y.l) @ x.l)

    @axiom
    def cups_coherence[M: Atom[C0], N: Atom[C0], X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, Tensor[M, X]], y: Var[C0, Tensor[N, Y]]
    ) -> Equation[Hom[
            C1, Tensor[M, X, N, Y, R[Tensor[M, X, N, Y]]], Unit[C0]]]:
        """ Monoidal coherence of cups. """
        return cls.Equation(
            cls.cups(x @ y, (x @ y).r),
            x @ cls.cups(y, y.r) @ x.r >> cls.cups(x, x.r))

    @axiom
    def transpose_contravariance[A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[Hom[C1, R[C], R[A]]]:
        """ Transposition reverses composition. """
        return cls.Equation(
            (f >> g).transpose(), g.transpose() >> f.transpose())

    @axiom
    def rotate_contravariance[A: Obj[C0], B: Obj[C0], C: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, B, C]
    ) -> Equation[Hom[C1, R[C], R[A]]]:
        """ Rotation, i.e. the right adjoint, reverses composition. """
        return cls.Equation((f >> g).r, g.r >> f.r)

    @axiom
    def adjunction[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, B]]:
        """ The left and right adjoints are mutually inverse. """
        return cls.Equation(f.l.r, f, f.r.l)

    @rule
    def counit[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Hom[C1, Tensor[X, R[X]], Unit[C0]]:
        """ The counit of a duality, i.e. a cup ``X @ X.r -> X[:0]``. """
        return cls.cups(x, x.r)

    @rule
    def unit[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Hom[C1, Unit[C0], Tensor[X, L[X]]]:
        """ The unit of a duality, i.e. a cap ``X[:0] -> X @ X.l``. """
        return cls.caps(x, x.l)


class PivotalCategory[
        C0: Pregroup, C1: PivotalCategory](
            RigidCategory[C0, C1], TracedCategory[C0, C1]):
    """
    A pivotal category is a :class:`RigidCategory` where the left and right
    adjoints coincide, hence it is also a :class:`TracedCategory`, a planar
    one with no swap to yank: a feedback category whose delay is the
    identity by default, as the twist of a :class:`CompactCategory` is. A
    category may choose another delay, a strong monoidal endofunctor, which
    preserves duals.
    """
    yanking = TracedCategory.yanking.inapplicable(
        messages.PLANAR_YANKING)

    @axiom
    def self_dual[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Var[C0, R[X]]]:
        """ The left and right adjoints of an object are equal. """
        return Equation(x.r, x.l)

    @axiom
    def pivotality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, L[B], L[A]]]:
        """ The left and right transposes are equal. """
        return cls.Equation(f.transpose(left=True), f.transpose())

    @axiom
    def trace_duals[Γ: Obj[C0], Δ: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, M], Tensor[Δ, M]], mem: Var[C0, M]
    ) -> Equation[Hom[C1, Γ, Δ]]:
        """
        The trace is a cap, then the morphism, then a cup: the trace stays a
        primitive, as a spider stays distinct from a cup, and this law says
        what it is.
        """
        n = len(mem)
        dom, cod = f.dom[:len(f.dom) - n], f.cod[:len(f.cod) - n]
        return cls.Equation(
            f.trace(n),
            dom @ cls.caps(mem, mem.r) >> f @ mem.r
            >> cod @ cls.cups(mem, mem.r))


class BraidedCategory[
        C0: ColouredMonoid, C1: BraidedCategory](SpacialCategory[C0, C1]):
    """
    A braided category is a :class:`MonoidalCategory` with a method
    :code:`braid` for the natural isomorphism :code:`x @ y -> y @ x`. It is
    a :class:`SpacialCategory`: a scalar slides along the braid of the unit.

    The inverse of a braid is :meth:`braid_inverse`, its :code:`dagger`
    unless a subclass says otherwise, which :meth:`braid_then_inverse`,
    :meth:`inverse_then_braid` and :meth:`inverse_braiding` state it by;
    a :class:`SymmetricCategory` declares the first two inapplicable, its
    swap being its own inverse.
    """
    @classmethod
    @abstractmethod
    def braid(cls, left: C0, right: C0) -> C1:
        """
        The braid of two objects, to be instantiated.

        Parameters:
            left : The object on the left of the braid.
            right : The object on the right of the braid.
        """

    @classmethod
    def braid_inverse(cls, left: C0, right: C0) -> C1:
        """
        The inverse of the braid of two objects, from ``right @ left`` to
        ``left @ right``, by default its dagger.

        Parameters:
            left : The object on the left of the braid.
            right : The object on the right of the braid.

        Example
        -------
        >>> from discopy.braided import Ty, Diagram
        >>> x, y = Ty("x"), Ty("y")
        >>> assert Diagram.braid_inverse(x, y) == Diagram.braid(x, y).dagger()
        """
        return cls.braid(left, right).dagger()

    @axiom
    def braid_then_inverse[X: Atom[C0], Y: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[X, Y], Tensor[X, Y]]]:
        """ The braid followed by its inverse is the identity. """
        return cls.Equation(
            cls.braid(x, y) >> cls.braid_inverse(x, y), cls.id(x @ y))

    @axiom
    def inverse_then_braid[X: Atom[C0], Y: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Y, X], Tensor[Y, X]]]:
        """ The inverse of the braid followed by it is the identity. """
        return cls.Equation(
            cls.braid_inverse(x, y) >> cls.braid(x, y), cls.id(y @ x))

    @axiom
    def hexagon_left[X: Atom[C0], Y: Atom[C0], Z: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y], z: Var[C0, Z]
    ) -> Equation[Hom[C1, Tensor[X, Y, Z], Tensor[Y, Z, X]]]:
        """ The left hexagon equation. """
        return cls.Equation(
            cls.braid(x, y @ z), cls.braid(x, y) @ z >> y @ cls.braid(x, z))

    @axiom
    def hexagon_right[X: Atom[C0], Y: Atom[C0], Z: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y], z: Var[C0, Z]
    ) -> Equation[Hom[C1, Tensor[X, Y, Z], Tensor[Z, X, Y]]]:
        """ The right hexagon equation. """
        return cls.Equation(
            cls.braid(x @ y, z), x @ cls.braid(y, z) >> cls.braid(x, z) @ y)

    @axiom
    def braid_naturality[A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D]
    ) -> Equation[Hom[C1, Tensor[A, C], Tensor[D, B]]]:
        """ Naturality of the braid. """
        return cls.Equation(
            f @ g >> cls.braid(f.cod, g.cod),
            cls.braid(f.dom, g.dom) >> g @ f)

    @rule
    def braiding[X: Atom[C0], Y: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Hom[C1, Tensor[X, Y], Tensor[Y, X]]:
        """ The braid of two atoms. """
        return cls.braid(x, y)

    @rule
    def inverse_braiding[X: Atom[C0], Y: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Hom[C1, Tensor[Y, X], Tensor[X, Y]]:
        """ The inverse of the braid of two atoms. """
        return cls.braid_inverse(x, y)


class PROB[C1: PROB](PRO[C1], BraidedCategory[Nat, C1]):
    """
    A PROB is a :class:`BraidedCategory` whose objects are the natural
    numbers :class:`Nat`, i.e. the free braided category on one generator.
    """


class BalancedCategory[C0: ColouredMonoid, C1: BalancedCategory](
        BraidedCategory[C0, C1]):
    """
    A balanced category is a :class:`BraidedCategory` with a method
    :code:`twist` for the natural automorphism :code:`x -> x`.
    """
    @classmethod
    @abstractmethod
    def twist(cls, dom: C0) -> C1:
        """
        The twist on an object, to be instantiated.

        Parameters:
            dom : The object on which to take the twist.
        """

    @axiom
    def balanced_twist[X: Atom[C0], Y: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[X, Y], Tensor[X, Y]]]:
        """ Compatibility of the twist and braid. """
        return cls.Equation(
            cls.twist(x @ y),
            cls.braid(x, y) >> cls.twist(y) @ cls.twist(x)
            >> cls.braid(y, x))

    @axiom
    def twist_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, B]]:
        """ Naturality of the twist. """
        return cls.Equation(
            f >> cls.twist(f.cod), cls.twist(f.dom) >> f)

    @axiom
    def twist_unit(cls) -> Equation[Hom[C1, Unit[C0], Unit[C0]]]:
        """ The twist of the unit is the identity. """
        unit = cls.ob()
        return cls.Equation(cls.twist(unit), cls.id(unit))

    @rule
    def twisting[X: Atom[C0]](cls, x: Var[C0, X]) -> Hom[C1, X, X]:
        """ The twist of an atom. """
        return cls.twist(x)

    @rule
    def inverse_twisting[X: Atom[C0]](
            cls, x: Var[C0, X]) -> Hom[C1, X, X]:
        """ The inverse of the twist of an atom. """
        return cls.twist(x).dagger()


class SymmetricCategory[
        C0: ColouredMonoid, C1: SymmetricCategory](BalancedCategory[C0, C1]):
    """
    A symmetric category is a :class:`BraidedCategory` where the braid is its
    own inverse called :code:`swap` for the symmetry :code:`x @ y -> y @ x`.
    It is a :class:`BalancedCategory` whose twist is the identity.
    """
    @classmethod
    def twist(cls, dom: C0) -> C1:
        """
        The twist of a symmetric category, the identity.

        Parameters:
            dom : The object on which to take the twist.

        >>> from discopy.symmetric import Ty, Diagram
        >>> assert Diagram.twist(Ty("x")) == Diagram.id(Ty("x"))
        """
        return cls.id(dom)

    @classmethod
    @abstractmethod
    def swap(cls, left: C0, right: C0) -> C1:
        """
        The swap of two objects, to be instantiated.

        Parameters:
            left : The object on the left of the swap.
            right : The object on the right of the swap.
        """

    @classmethod
    def permutation(cls, xs: Sequence[int], doms: Sequence[C0]) -> C1:
        """
        Compose braids to permute the objects in ``doms``, so that a braided
        category derives the permutations of a symmetric one, whose braid is
        its swap, see :attr:`permuting`.
        """
        xs, doms = list(xs), list(doms)
        if list(range(len(doms))) != sorted(xs):
            raise ValueError(messages.WRONG_PERMUTATION.format(len(doms), xs))
        tensor = lambda objects: cls.ob().tensor(*objects)
        result, done = cls.id(tensor(doms)), cls.ob()
        while xs != list(range(len(xs))):
            i = xs[0]
            left, head = tensor(doms[:i]), tensor(doms[i:i + 1])
            result >>= done @ cls.braid(left, head) @ tensor(doms[i + 1:])
            done, doms = done @ head, doms[:i] + doms[i + 1:]
            xs = [x - 1 if x > i else x for x in xs[1:]]
        return result

    @rule
    def permuting[N: Nat](
            cls, xs: Perm[N], doms: Objs[C0, N]) -> C1:
        """
        The permutation of ``N`` objects, an admissible rule: every
        symmetric category derives it from :meth:`swap`, see
        :meth:`permutation`, and a free one writes it as a box of its own.

        >>> from discopy.symmetric import Diagram, Permutation, Ty
        >>> x, y = Ty("x"), Ty("y")
        >>> perm = Diagram.permuting([1, 0], (x, y))
        >>> assert perm == Permutation(x @ y, [1, 0]) == Diagram.swap(x, y)
        """
        return cls.permutation(xs, doms)

    @classmethod
    def from_permutation(cls, perm: Sequence[int], dom: C0) -> C1:
        """
        The permutation of the atomic objects of ``dom`` by
        :meth:`permutation`, i.e. a composition of swaps unless the category
        writes it directly; a free category overrides it with a native box,
        see :meth:`~discopy.symmetric.Diagram.from_permutation`.
        """
        return cls.permutation(perm, dom)  # ty: ignore[invalid-argument-type]

    @classmethod
    def braid(cls, left: C0, right: C0) -> C1:
        return cls.swap(left, right)

    @classmethod
    def braid_inverse(cls, left: C0, right: C0) -> C1:
        """
        The inverse of the braid of two objects, the swap of ``right`` and
        ``left``, so that a symmetric category needs no dagger.

        Parameters:
            left : The object on the left of the braid.
            right : The object on the right of the braid.
        """
        return cls.swap(right, left)

    @axiom
    def permutation_identity[N: Nat](
            cls, doms: Objs[C0, N]) -> Equation[C1]:
        """ The permutation that leaves every object in place. """
        return cls.Equation(
            cls.permutation(range(len(doms)), doms),
            cls.id(cls.ob().tensor(*doms)))

    @axiom
    def permutation_composition[N: Nat](
            cls, xs: Perm[N], ys: Perm[N], doms: Objs[C0, N]
    ) -> Equation[C1]:
        """ Permuting by ``xs`` then ``ys`` permutes by their composite. """
        moved = [doms[x] for x in xs]
        return cls.Equation(
            cls.permutation(xs, doms) >> cls.permutation(ys, moved),
            cls.permutation([xs[y] for y in ys], doms))

    @axiom
    def permutation_inverse[N: Nat](
            cls, xs: Perm[N], doms: Objs[C0, N]) -> Equation[C1]:
        """ A permutation followed by its inverse is the identity. """
        moved = [doms[x] for x in xs]
        inverse = [xs.index(i) for i in range(len(xs))]
        return cls.Equation(
            cls.permutation(xs, doms) >> cls.permutation(inverse, moved),
            cls.id(cls.ob().tensor(*doms)))

    @axiom
    def permutation_swaps[N: Nat](
            cls: type[C1], xs: Perm[N], doms: Objs[C0, N]
    ) -> Equation[C1]:
        """ A permutation is the composite of swaps, whatever overrides it. """
        return cls.Equation(
            cls.permutation(xs, doms),
            SymmetricCategory.permutation.__func__(cls, xs, doms))

    @axiom
    def swap_inverse[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[X, Y], Tensor[X, Y]]]:
        """ Involutivity of the swap. """
        return cls.Equation(
            cls.swap(x, y) >> cls.swap(y, x), cls.id(x @ y))

    @rule
    def inverse_braiding[X: Atom[C0], Y: Atom[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Hom[C1, Tensor[Y, X], Tensor[X, Y]]:
        """ The inverse of the braid of two atoms, the swap the other way. """
        return cls.swap(y, x)

    @rule
    def inverse_twisting[X: Atom[C0]](
            cls, x: Var[C0, X]) -> Hom[C1, X, X]:
        """
        The inverse of the twist of an atom, the identity.

        >>> from discopy.symmetric import Ty, Diagram
        >>> assert Diagram.inverse_twisting(Ty("x")) == Diagram.id(Ty("x"))
        """
        return cls.id(x)

    braid_then_inverse = BraidedCategory.braid_then_inverse.inapplicable(
        messages.SWAP_INVOLUTION)
    inverse_then_braid = BraidedCategory.inverse_then_braid.inapplicable(
        messages.SWAP_INVOLUTION)

    def left_trace(self, n: int = 1) -> C1:
        """
        The trace over the first ``n`` objects, as the trace over the last
        ``n`` between swaps: the left trace of a symmetric category that only
        implements the right one, see :meth:`TracedCategory.trace`.

        Parameters:
            n : The number of objects to trace over.
        """
        mem, dom, cod = self.dom[:n], self.dom[n:], self.cod[n:]
        return (self.swap(dom, mem) >> self >> self.swap(mem, cod)).trace(n)


class PROP[C1: PROP](PROB[C1], SymmetricCategory[Nat, C1]):
    """
    A PROP is a :class:`SymmetricCategory` whose objects are the natural
    numbers :class:`Nat`, i.e. the free symmetric category on one generator.
    """


class RigCategory[C0: NearSemiring, C1: RigCategory](
        MonoidalCategory[C0, C1]):
    """
    A `rig category <https://ncatlab.org/nlab/show/rig+category>`_, also
    called bimonoidal, is a :class:`MonoidalCategory`, its tensor ``@`` the
    product :math:`\\otimes`, with a second, symmetric monoidal product,
    the sum :meth:`oplus` :math:`\\oplus`, also written ``|``, over which
    it distributes, see :cite:t:`Laplaza72`. The product need not be
    symmetric nor even bifunctorial.

    The symmetric monoidal structure of the sum is that of the
    :meth:`additive` view, where the laws of :class:`SymmetricCategory`
    check it, and its objects ``C0`` are a :class:`NearSemiring`, sums of
    products in normal form: the right distributor and the annihilators are
    identities, the left distributor :meth:`distributor` an arrow. The laws
    stated here are those that relate the two products.

    Example
    -------
    >>> from discopy.python import Function, Ty
    >>> f, g = Function(lambda x: x + 1, int, int), Function(str, int, str)
    >>> assert (f | g)(1, 1) == ("1", 1) and (f @ g)(1, 2) == (2, "2")
    >>> assert Function.distributivity_right(f, g, f)
    """
    @abstractmethod
    def oplus(self, *others: C1) -> C1:
        """ The sum of an arrow with ``n >= 0`` others. """

    def __or__(self, other: C1) -> C1:
        return self.oplus(other)

    @classmethod
    @abstractmethod
    def oplus_swap(cls, x: C0, y: C0) -> C1:
        """
        The symmetry of the sum, from ``x | y`` to ``y | x``.

        >>> from discopy.python import Function, Ty
        >>> assert Function.oplus_swap(Ty(int), Ty(str))(1, 0) == (1, 1)
        """

    @classmethod
    @abstractmethod
    def distributor(cls, x: C0, y: C0, z: C0) -> C1:
        """
        The left distributor :math:`x \\otimes (y \\oplus z) \\to x
        \\otimes y \\oplus x \\otimes z`, a permutation of summands.
        """

    @classmethod
    def additive(cls) -> type[Additive]:
        """
        The view whose tensor is the sum, see :class:`Additive`.

        >>> from discopy.python import Function
        >>> assert issubclass(Function.additive(), SymmetricCategory)
        """
        return Additive[cls]  # ty: ignore[invalid-type-form]

    @rule
    def plus[A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D]
    ) -> Hom[C1, Plus[A, C], Plus[B, D]]:
        """
        The sum of two arrows.

        >>> from discopy.python import Function
        >>> f, g = Function(lambda x: x + 1, int, int), Function(str, int, str)
        >>> assert Function.plus(f, g)(1, 1) == ("1", 1)
        """
        return f | g

    @rule
    def distribute[X: Obj[C0], Y: Obj[C0], Z: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y], z: Var[C0, Z]
    ) -> Hom[C1, Tensor[X, Plus[Y, Z]],
             Plus[Tensor[X, Y], Tensor[X, Z]]]:
        """ The left distributor of three objects. """
        return cls.distributor(x, y, z)

    @axiom
    def plus_identity[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Plus[X, Y], Plus[X, Y]]]:
        """ The sum of identities is an identity. """
        return cls.Equation(cls.id(x) | cls.id(y), cls.id(x | y))

    @axiom
    def distributivity_right[
            A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0], U: Obj[C0],
            V: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D], h: Hom[C1, U, V]
    ) -> Equation[Hom[C1, Tensor[Plus[A, C], U], Tensor[Plus[B, D], V]]]:
        """ The product distributes over the sum on the right, strictly. """
        return cls.Equation((f | g) @ h, (f @ h) | (g @ h))

    @axiom
    def distributivity_left[
            A: Obj[C0], B: Obj[C0], C: Obj[C0], D: Obj[C0], U: Obj[C0],
            V: Obj[C0]](
            cls, f: Hom[C1, A, B], g: Hom[C1, C, D], h: Hom[C1, U, V]
    ) -> Equation[Hom[C1, Tensor[A, Plus[C, U]],
                      Plus[Tensor[B, D], Tensor[B, V]]]]:
        """ The left distributor is natural. """
        return cls.Equation(
            (f @ (g | h)) >> cls.distributor(f.cod, g.cod, h.cod),
            cls.distributor(f.dom, g.dom, h.dom) >> ((f @ g) | (f @ h)))

    @axiom
    def annihilation[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, Zero[C0], Zero[C0]]]:
        """ The product with the identity of the zero is that identity. """
        zero = cls.id(cls.ob.zero())
        return cls.Equation(f @ zero, zero, zero @ f)


class MarkovCategory[
        C0: ColouredMonoid, C1: MarkovCategory](SymmetricCategory[C0, C1]):
    """
    A Markov category is a :class:`SymmetricCategory` with a method
    :code:`copy` for the supply of commutative comonoids: ``copy(x, n)`` is
    the comultiplication into ``n`` copies and :meth:`discard` its counit,
    the case ``n = 0``. The laws of a commutative comonoid and the coherence
    of the supply with the tensor are stated here, see
    :class:`ComarkovCategory` for the dual.
    """
    @classmethod
    @abstractmethod
    def copy(cls, x: C0, n: int = 2) -> C1:
        """
        Make :code:`n` copies of a given object :code:`x`.

        Parameters:
            x : The object to copy.
            n : The number of copies.
        """

    @classmethod
    def discard(cls, x: C0) -> C1:
        """
        The counit of the comonoid on :code:`x`, i.e. no copy of it at all.

        Parameters:
            x : The object to discard.
        """
        return cls.copy(x, 0)

    @classmethod
    def cofunction(cls, xs: Sequence[int], doms: Sequence[C0]) -> C1:
        """
        The cofunction that copies, discards and permutes the objects in
        ``doms`` so that output ``i`` is a copy of ``doms[xs[i]]``, i.e. the
        function ``xs`` from outputs to inputs read backwards: the copies of
        each object, as many as the outputs that read it, then the
        permutation that puts each copy in its place, see
        :meth:`~discopy.python.finset.Function.factorise`.

        Parameters:
            xs : The object of ``doms`` that each output reads.
            doms : The objects to copy, discard and permute.

        Example
        -------
        Over integer matrices, output ``i`` reads input ``xs[i]``:

        >>> from discopy.matrix import Matrix
        >>> f = Matrix[int].cofunction([1, 0, 0], [Nat(1), Nat(1)])
        >>> f.array.tolist()
        [[0, 1, 1], [1, 0, 0]]
        """
        from discopy.python.finset import Function
        doms = list(doms)
        counts, perm = Function(
            list(xs), Nat(len(xs)), Nat(len(doms))).factorise()
        copies = list(map(cls.copy, doms, counts)) or [cls.id(cls.ob())]
        return copies[0].tensor(*copies[1:]) >> cls.permutation(
            perm, [dom for dom, n in zip(doms, counts) for _ in range(n)])

    @classmethod
    def from_cofunction(cls, cofunc: Sequence[int], dom: C0) -> C1:
        """
        The cofunction on the atomic objects of ``dom`` by
        :meth:`cofunction`; a free category overrides it with a native box,
        see :meth:`~discopy.markov.Diagram.from_cofunction`.

        >>> from discopy.matrix import Matrix
        >>> assert Matrix[int].from_cofunction([1, 0, 0], Nat(2))\\
        ...     == Matrix[int].cofunction([1, 0, 0], [Nat(1), Nat(1)])
        """
        return cls.cofunction(
            cofunc, [dom[i:i + 1] for i in range(len(dom))])

    @axiom
    def copy_counitality[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, X, X]]:
        """ Discarding either of two copies leaves the object itself. """
        copy, discard, identity = cls.copy(x), cls.discard(x), cls.id(x)
        return cls.Equation(
            copy >> discard @ identity, identity, copy >> identity @ discard)

    @axiom
    def copy_coassociativity[X: Obj[C0]](
            cls, x: Var[C0, X])\
            -> Equation[Hom[C1, X, Tensor[X, X, X]]]:
        """ Copying either of two copies gives the three copies. """
        copy, identity = cls.copy(x), cls.id(x)
        return cls.Equation(
            copy >> copy @ identity, cls.copy(x, 3), copy >> identity @ copy)

    @axiom
    def copy_cocommutativity[X: Obj[C0]](
            cls, x: Var[C0, X])\
            -> Equation[Hom[C1, X, Tensor[X, X]]]:
        """ The two copies of an object are interchangeable. """
        copy = cls.copy(x)
        return cls.Equation(copy >> cls.swap(x, x), copy)

    @axiom
    def discard_coherence[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[X, Y], Unit[C0]]]:
        """ Monoidal coherence of discarding. """
        return cls.Equation(
            cls.copy(x @ y, 0), cls.copy(x, 0) @ cls.copy(y, 0))

    @axiom
    def copy_coherence[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y])\
            -> Equation[Hom[C1, Tensor[X, Y], Tensor[X, Y, X, Y]]]:
        """
        Copying a tensor is copying its factors, with the inner copies
        swapped so that each copy of the tensor comes together.
        """
        return cls.Equation(
            cls.copy(x @ y),
            cls.copy(x) @ cls.copy(y)
            >> cls.id(x) @ cls.swap(x, y) @ cls.id(y))

    @rule
    def comultiplication[X: Atom[C0], N: Nat](
            cls, x: Var[C0, X], n: Var[int, N]
    ) -> Hom[C1, X, Repeat[X, N]]:
        """ The comultiplication of an atom, ``n`` copies ``X -> X ** n``. """
        return cls.copy(x, n)


class CartesianCategory[
        C0: ColouredMonoid, C1: CartesianCategory](MarkovCategory[C0, C1]):
    """
    A cartesian category is a :class:`MarkovCategory` where copy and discard
    are natural, i.e. where every morphism is deterministic and total, so
    that the tensor is the categorical product, see :cite:t:`Fox76`: a
    morphism into ``x @ y`` is a pair of morphisms, its projections, and the
    pairing of ``f`` and ``g`` is ``copy >> f @ g``.

    Example
    -------
    Integer matrices with the direct sum are cartesian, the direct sum being
    a biproduct, see :class:`BiproductCategory`:

    >>> from discopy.matrix import Matrix
    >>> M, x = Matrix[int], Nat(1)
    >>> f = M([[2]], 1, 1)
    >>> assert issubclass(M, CartesianCategory)
    >>> assert f >> M.copy(x) == M.copy(x) >> f @ f
    """
    @axiom
    def copy_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, Tensor[B, B]]]:
        """ Copying the output is applying the box to two copies. """
        return cls.Equation(
            f >> cls.copy(f.cod), cls.copy(f.dom) >> f @ f)

    @axiom
    def discard_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, A, Unit[C0]]]:
        """ Discarding the output is discarding the input. """
        return cls.Equation(
            f >> cls.discard(f.cod), cls.discard(f.dom))


class ComarkovCategory[
        C0: ColouredMonoid, C1: ComarkovCategory](SymmetricCategory[C0, C1]):
    """
    A comarkov category is a :class:`SymmetricCategory` with a method
    :code:`merge` for the supply of commutative monoids: ``merge(x, n)`` is
    the multiplication of ``n`` copies and :meth:`noise` its unit, the case
    ``n = 0``. It is the dual of a :class:`MarkovCategory`: a category is
    comarkov when its opposite is Markov. The laws of a commutative monoid
    and the coherence of the supply with the tensor are stated here.
    """
    @classmethod
    @abstractmethod
    def merge(cls, x: C0, n: int = 2) -> C1:
        """
        Merge :code:`n` copies of a given object :code:`x` into one.

        Parameters:
            x : The object to merge.
            n : The number of copies.
        """

    @classmethod
    def noise(cls, x: C0) -> C1:
        """
        The unit of the monoid on :code:`x`, i.e. the merge of no copy at
        all: the state every object carries, dual to
        :meth:`MarkovCategory.discard`.

        Parameters:
            x : The object of the noise.
        """
        return cls.merge(x, 0)

    @classmethod
    def function(cls, xs: Sequence[int], cods: Sequence[C0]) -> C1:
        """
        The function that permutes, merges and adds noise to the objects in
        ``cods`` so that input ``i`` goes to ``cods[xs[i]]``, the dual of
        :meth:`MarkovCategory.cofunction`: the permutation that puts the
        inputs in place then the merges of each object, as many as the
        inputs that go to it.

        Parameters:
            xs : The object of ``cods`` that each input goes to.
            cods : The objects to merge into.

        Example
        -------
        Over integer matrices, input ``i`` goes to output ``xs[i]``, the
        dagger of the cofunction of the same list:

        >>> from discopy.matrix import Matrix
        >>> f = Matrix[int].function([1, 0, 0], [Nat(1), Nat(1)])
        >>> f.array.tolist()
        [[0, 1], [1, 0], [1, 0]]
        >>> assert f == Matrix[int].cofunction(
        ...     [1, 0, 0], [Nat(1), Nat(1)]).dagger()
        """
        from discopy.python.finset import Function
        cods = list(cods)
        counts, perm = Function(
            list(xs), Nat(len(xs)), Nat(len(cods))).factorise()
        merges = list(map(cls.merge, cods, counts)) or [cls.id(cls.ob())]
        return cls.permutation(perm.dagger(), [cods[i] for i in xs])\
            >> merges[0].tensor(*merges[1:])

    @classmethod
    def from_function(cls, func: Sequence[int], cod: C0) -> C1:
        """
        The function on the atomic objects of ``cod`` by :meth:`function`;
        a free category overrides it with a native box, see
        :meth:`~discopy.comarkov.Diagram.from_function`.

        >>> from discopy.matrix import Matrix
        >>> assert Matrix[int].from_function([1, 0, 0], Nat(2))\\
        ...     == Matrix[int].function([1, 0, 0], [Nat(1), Nat(1)])
        """
        return cls.function(func, [cod[i:i + 1] for i in range(len(cod))])

    @axiom
    def merge_associativity[X: Obj[C0]](
            cls, x: Var[C0, X])\
            -> Equation[Hom[C1, Tensor[X, X, X], X]]:
        """ Merging either of two merges gives the merge of three. """
        merge, identity = cls.merge(x), cls.id(x)
        return cls.Equation(
            merge @ identity >> merge, cls.merge(x, 3),
            identity @ merge >> merge)

    @axiom
    def merge_commutativity[X: Obj[C0]](
            cls, x: Var[C0, X])\
            -> Equation[Hom[C1, Tensor[X, X], X]]:
        """ The two copies merged into an object are interchangeable. """
        merge = cls.merge(x)
        return cls.Equation(cls.swap(x, x) >> merge, merge)

    @axiom
    def merge_unitality[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, X, X]]:
        """ Merging the object with noise on either side leaves it itself. """
        merge, noise, identity = cls.merge(x), cls.noise(x), cls.id(x)
        return cls.Equation(
            noise @ identity >> merge, identity, identity @ noise >> merge)

    @axiom
    def merge_coherence[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y])\
            -> Equation[Hom[C1, Tensor[X, Y, X, Y], Tensor[X, Y]]]:
        """
        Merging a tensor is swapping the inner factors so that the copies
        of each factor come together, then merging its factors.
        """
        return cls.Equation(
            cls.merge(x @ y),
            cls.id(x) @ cls.swap(y, x) @ cls.id(y)
            >> cls.merge(x) @ cls.merge(y))

    @rule
    def multiplication[X: Atom[C0], N: Nat](
            cls, x: Var[C0, X], n: Var[int, N]
    ) -> Hom[C1, Repeat[X, N], X]:
        """ The multiplication of an atom, ``n`` copies ``X ** n -> X``. """
        return cls.merge(x, n)


class Sums[summand](Monoid["Sums"], TestableGeneric):
    """
    An element of a near-semiring ``summand`` seen with its sum as tensor
    ``@``: the objects of the :class:`Additive` view of a rig category. It
    is the sum of its arguments, each cast into ``summand``.

    Parameters:
        summands : The summands, e.g. Python types for Python functions.

    Example
    -------
    >>> from discopy.python import Ty
    >>> x = Sums[Ty](int, str)
    >>> assert x.inside == Ty(int) | Ty(str) and len(x) == 2
    >>> assert x == Sums[Ty](int) @ Sums[Ty](str) and x[1] == Sums[Ty](str)
    """
    summand = NearSemiring

    @classmethod
    def checked_params(cls) -> tuple:
        """ None: the near-semirings it wraps state their own laws. """
        return ()

    def __init__(self, *summands):
        self.inside = self.summand.zero().oplus(
            *map(self.summand.cast, summands))

    def tensor(self, *others: Sums) -> Sums:
        if not all(isinstance(other, type(self)) for other in others):
            return NotImplemented  # This allows whiskering on the left.
        return type(self)(self.inside.oplus(*(x.inside for x in others)))

    def __len__(self) -> int:
        return len(self.inside.summands)

    def __getitem__(self, key: int | slice) -> Sums:
        summands = self.inside.summands[key]
        return type(self)(*summands) if isinstance(key, slice)\
            else type(self)(summands)

    def __pow__(self, n_times: SupportsIndex) -> Sums:
        return type(self)(*index(n_times) * [self.inside])

    def unwind(self) -> Sums:
        """ The identity: a sum has no winding, see ``monoidal.Ty.unwind``. """
        return self

    @classmethod
    def strategy(cls, dom=None, cod=None):
        """
        Generate the sums of the summands that ``summand`` generates.

        >>> from discopy.python import Ty
        >>> assert isinstance(Sums[Ty].strategy().example(), Sums[Ty])
        """
        if (dom, cod) != (None, None):
            raise ValueError("A sum has a single object, None.")
        return cls.summand.strategy().map(lambda x: cls(*x.summands))

    @classmethod
    def generator_strategy(cls):
        """
        Generate the sums of one summand, that ``summand`` generates.

        >>> from discopy.python import Ty
        >>> assert len(Sums[Ty].generator_strategy().example()) == 1
        """
        return cls.summand.generator_strategy().map(cls)

    def __eq__(self, other):
        return type(self) is type(other) and self.inside == other.inside

    def __hash__(self):
        return hash(self.inside)

    def __repr__(self):
        return f"{factory_name(get_origin(type(self)))}"\
            f"[{factory_name(self.summand)}]({self.inside!r})"


@dataclass
class Additive[category](SymmetricCategory, TestableGeneric):
    """
    An arrow of a rig category ``category`` seen with its sum as tensor:
    its ``inside`` is the arrow, its boundary the :class:`Sums` of that of
    the arrow, its tensor the :meth:`~RigCategory.oplus` of the category and
    its swap the :meth:`~RigCategory.oplus_swap`. The laws of
    :class:`SymmetricCategory` on it are the laws of the sum.

    Parameters:
        inside (category) : The arrow of the rig category.

    Example
    -------
    >>> from discopy.python import Function
    >>> view = Additive[Function]
    >>> f = view(Function(lambda x: x + 1, int, int))
    >>> assert (f @ f).dom == f.dom @ f.dom == view.ob(int, int)
    >>> assert (view.swap(f.dom, f.dom) >> f @ f).inside(1, 0) == (2, 1)
    """
    category = RigCategory
    inside: category

    ob = classproperty(lambda cls: Sums[cls.category.ob])

    @classmethod
    def checked_params(cls) -> tuple:
        """ None until a rig category has a strategy of its own. """
        return ()

    @classmethod
    def Equation(cls, *terms: Additive) -> AbstractEquation:
        """ The arrows compared as the category compares those inside. """
        return AbstractEquation(*terms).modulo(
            lambda term: quotient(cls.category, term.inside))

    @property
    def dom(self) -> Sums:
        """ The domain of the arrow inside, seen as a sum. """
        return self.ob(self.inside.dom)

    @property
    def cod(self) -> Sums:
        """ The codomain of the arrow inside, seen as a sum. """
        return self.ob(self.inside.cod)

    @classmethod
    def id(cls, dom: Sums | None = None) -> Additive:
        """ The identity of the category on the sum inside ``dom``. """
        dom = cls.ob() if dom is None else cls.ob.cast(dom)
        return cls(cls.category.id(dom.inside))

    def then(self, *others: Additive) -> Additive:
        """ The composition of the category. """
        return type(self)(self.inside.then(*(f.inside for f in others)))

    def tensor(self, *others: Additive) -> Additive:
        """ The sum of the category. """
        return type(self)(self.inside.oplus(*(f.inside for f in others)))

    @classmethod
    def swap(cls, left: Sums, right: Sums) -> Additive:
        """ The symmetry of the sum of the category. """
        left, right = map(cls.ob.cast, (left, right))
        return cls(cls.category.oplus_swap(left.inside, right.inside))


class AdditiveComarkov(Additive, ComarkovCategory):
    """
    The additive view of a rig category whose sum has merges, e.g. the
    codiagonal of a disjoint union.

    >>> from discopy.python import Function, Ty
    >>> view = Function.additive()
    >>> assert view.merge(Ty(int)).inside(3, 1) == 3
    """
    @classmethod
    def merge(cls, x: Sums, n: int = 2) -> AdditiveComarkov:
        """ The merge of ``n`` summands ``x`` in the category. """
        return cls(cls.category.merge(cls.ob.cast(x).inside, n))


class AdditiveTraced(Additive, TracedCategory):
    """
    The additive view of a rig category whose sum has a trace, e.g. a loop
    on the tag of a disjoint union.

    >>> from discopy.python import Function, Ty
    >>> countdown = Function(
    ...     lambda n, tag: (n - 1, 1) if n else (n, 0),
    ...     Ty(int) | Ty(int), Ty(int) | Ty(int))
    >>> assert Function.additive()(countdown).trace().inside(3) == 0
    """
    def trace(self, n: int = 1, left: bool = False) -> AdditiveTraced:
        """ The trace of the sum of the category, its ``oplus_trace``. """
        if n == 0:
            return self
        if left:
            return self.left_trace(n)
        return type(self)(self.inside.oplus_trace(n))


class BiproductCategory[C0: ColouredMonoid, C1: BiproductCategory](
        CartesianCategory[C0, C1], ComarkovCategory[C0, C1]):
    """
    A biproduct category is a :class:`CartesianCategory` and a
    :class:`ComarkovCategory` where copy, discard, merge and noise are
    natural, i.e. where the tensor is both a product and a coproduct, see
    :cite:t:`Selinger10` §6.3. Each hom-set is then a commutative monoid,
    copying then merging, and composition is bilinear. The bialgebra laws
    between copy and merge are the naturality of one in the other.

    With no boxes, the free biproduct category on one object is that of
    matrices over the natural numbers with the direct sum, see
    :meth:`matrix`.

    Example
    -------
    Integer matrices with the direct sum form a biproduct category, where
    merging then copying is the matrix of ones:

    >>> from discopy.matrix import Matrix
    >>> M = Matrix[int]
    >>> assert issubclass(M, BiproductCategory)
    >>> x = Nat(1)
    >>> assert M.merge(x) >> M.copy(x) == M([[1, 1], [1, 1]], 2, 2)
    """
    @classmethod
    def matrix(cls, array: Sequence[Sequence[int]], doms: Sequence[C0],
               cods: Sequence[C0]) -> C1:
        """
        The plumbing with ``array[i][j]`` paths from ``doms[i]`` to
        ``cods[j]``, i.e. the span of finite sets with one point for each
        path: :meth:`cofunction` copies each input once for each path that
        leaves it, then :meth:`function` merges the paths into each output.

        Parameters:
            array : The number of paths from each input to each output.
            doms : The objects of the inputs.
            cods : The objects of the outputs.

        Example
        -------
        Over integer matrices, it is the matrix of blocks ``array[i][j]``
        times the identity:

        >>> from discopy.matrix import Matrix
        >>> f = Matrix[int].matrix([[1, 2]], [Nat(1)], [Nat(1), Nat(1)])
        >>> f.array.tolist()
        [[1, 2]]
        >>> Matrix[int].matrix([[-1]], [Nat(1)], [Nat(1)])
        Traceback (most recent call last):
            ...
        ValueError: Expected a natural number of paths, got [[-1]] instead.
        """
        rows = [[index(n) for n in row] for row in array]
        if len(rows) != len(doms)\
                or any(len(row) != len(cods) for row in rows):
            raise ValueError(messages.MATRIX_SHAPE.format(
                len(doms), len(cods), rows))
        if any(n < 0 for row in rows for n in row):
            raise ValueError(messages.NEGATIVE_PATHS.format(rows))
        paths = [(i, j) for i, row in enumerate(rows)
                 for j, n in enumerate(row) for _ in range(n)]
        return cls.cofunction([i for i, _ in paths], doms)\
            >> cls.function([j for _, j in paths], cods)

    @classmethod
    def from_matrix(cls, array: Sequence[Sequence[int]], dom: C0, cod: C0
                    ) -> C1:
        """
        The plumbing between the atomic objects of ``dom`` and ``cod`` by
        :meth:`matrix`; a free category overrides it with a native box, see
        :meth:`~discopy.biproduct.Diagram.from_matrix`.

        >>> from discopy.matrix import Matrix
        >>> assert Matrix[int].from_matrix([[1, 2]], Nat(1), Nat(2))\\
        ...     == Matrix[int].matrix([[1, 2]], [Nat(1)], [Nat(1), Nat(1)])
        """
        return cls.matrix(array, [dom[i:i + 1] for i in range(len(dom))],
                          [cod[j:j + 1] for j in range(len(cod))])

    @axiom
    def merge_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, Tensor[A, A], B]]:
        """ Merging the inputs is applying the box to each and merging. """
        return cls.Equation(
            cls.merge(f.dom) >> f, f @ f >> cls.merge(f.cod))

    @axiom
    def noise_naturality[A: Obj[C0], B: Obj[C0]](
            cls, f: Hom[C1, A, B]) -> Equation[Hom[C1, Unit[C0], B]]:
        """ Applying a box to noise is noise. """
        return cls.Equation(
            cls.noise(f.dom) >> f, cls.noise(f.cod))

    @axiom
    def bialgebra[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[
                C1, Tensor[X, X], Tensor[X, X]]]:
        """ Merging then copying is copying each, swapping and merging. """
        copy, merge, identity = cls.copy(x), cls.merge(x), cls.id(x)
        return cls.Equation(
            merge >> copy, copy @ copy >> identity @ cls.swap(x, x) @ identity
            >> merge @ merge)

    @axiom
    def copy_noise[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Unit[C0], Tensor[X, X]]]:
        """ Copying noise is two noises. """
        return cls.Equation(
            cls.noise(x) >> cls.copy(x), cls.noise(x) @ cls.noise(x))

    @axiom
    def discard_merge[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Tensor[X, X], Unit[C0]]]:
        """ Discarding a merge is discarding both of its inputs. """
        return cls.Equation(
            cls.merge(x) >> cls.discard(x), cls.discard(x) @ cls.discard(x))

    @axiom
    def discard_noise[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Unit[C0], Unit[C0]]]:
        """ Discarding noise is the identity of the unit. """
        return cls.Equation(
            cls.noise(x) >> cls.discard(x), cls.id(x[:0]))


class ClosedSymmetricCategory[
        C0: ResiduatedMonoid, C1: ClosedSymmetricCategory](
            ClosedMonoidalCategory[C0, C1], SymmetricCategory[C0, C1]):
    """
    A closed symmetric category is a symmetric :class:`ClosedMonoidalCategory`,
    i.e. a symmetric monoidal closed category, see
    :class:`ClosedMarkovCategory` for one with copy and discard.
    """

    @axiom
    def currying_symmetry[Γ: Obj[C0], E: Obj[C0], Z: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, E], Z], dom: Var[C0, Γ],
            exponent: Var[C0, E]) -> Equation[Hom[C1, Γ, Over[Z, E]]]:
        """ Currying on the left is currying on the right after a swap. """
        return cls.Equation(
            f.curry(dom=dom, exponent=exponent),
            (cls.swap(exponent, dom) >> f).curry(
                dom=dom, exponent=exponent, left=False))


class ClosedMarkovCategory[
        C0: ResiduatedMonoid, C1: ClosedMarkovCategory](
            ClosedSymmetricCategory[C0, C1], MarkovCategory[C0, C1]):
    """
    A closed Markov category is a :class:`ClosedSymmetricCategory` with copy
    and discard, i.e. which is also a :class:`MarkovCategory`.
    """


class BalancedTracedCategory[
        C0: ColouredMonoid, C1: BalancedTracedCategory](
            BalancedCategory[C0, C1], SpacialTracedCategory[C0, C1]):
    """
    A balanced traced category is a :class:`BalancedCategory` and a
    :class:`TracedCategory` whose yanking gives the twist, see
    :cite:t:`JoyalEtAl96`. It is a :class:`SpacialTracedCategory`: a left
    trace is a right trace braided round the other wires, see
    :cite:t:`Selinger10`.
    """
    @axiom
    def yanking[X: Atom[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, X, X]]:
        """
        Tracing the braid of an object with itself gives its twist, on
        either side, the yanking axiom of a balanced traced category, see
        :cite:t:`JoyalEtAl96`: the twist is the identity when the braid is a
        swap.
        """
        braid = cls.braid(x, x)
        return cls.Equation(
            braid.trace(mem=x, left=True),
            cls.twist(x),
            braid.trace(mem=x))


class SymmetricFeedbackCategory[
        C0: ColouredMonoid, C1: SymmetricFeedbackCategory](
            SymmetricCategory[C0, C1], FeedbackCategory[C0, C1]):
    """
    A symmetric feedback category is a :class:`FeedbackCategory` and a
    :class:`SymmetricCategory` whose :meth:`wait` is the feedback of the
    swap, the small loop equal to the big one, see :cite:t:`KatisEtAl02`
    and :cite:t:`DiLavoreEtAl22`.
    """
    @classmethod
    def wait(cls, dom: C0) -> C1:
        """
        The wait on an object, the feedback of its swap with its delay.

        Parameters:
            dom : The object to wait on.
        """
        delayed = cls.id(dom).delay().cod
        return cls.swap(dom, delayed).feedback(
            dom=dom, cod=delayed, mem=dom)

    @axiom
    def wait_swap[X: Obj[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, X, Delay[C1, X]]]:
        """ The wait is the feedback of the swap with its delay. """
        delayed = cls.id(x).delay().cod
        return cls.Equation(
            cls.wait(x), cls.swap(x, delayed).feedback(
                dom=x, cod=delayed, mem=x))


class RibbonCategory[C0: Pregroup, C1: RibbonCategory](
        PivotalCategory[C0, C1], BalancedTracedCategory[C0, C1]):
    """
    A ribbon category is a :class:`PivotalCategory` which is also a
    :class:`BalancedCategory`, i.e. where diagrams can draw knots and links:
    it yanks as a balanced traced category does, with the braid a planar
    pivotal category lacks.
    """
    yanking = BalancedTracedCategory.yanking


class GoISituation[C0: ColouredMonoid, C1: GoISituation](
        LinearCategory[C0, C1], TracedCategory[C0, C1],
        SymmetricCategory[C0, C1]):
    """
    A GoI situation :cite:p:`AbramskyEtAl02` is a traced symmetric monoidal
    category with a traced symmetric monoidal functor ``T``, here the
    :meth:`bang` of a :class:`LinearCategory` with its comonad and comonoid
    equalities, and a :meth:`reflexive` object ``U``: reflexive in the sense
    of Abramsky, Haghverdi and Scott, with ``U @ U``, the unit and ``TU`` as
    retracts. There is no standard name for a category with such an object,
    a C-monoid of Lambek and Scott being one object.

    * ``T`` is strong symmetric monoidal, the :meth:`colaxator` inverting
      the :meth:`laxator`, unit included, and sending the swap to the swap,
      see :meth:`bang_symmetry`,
    * ``T`` preserves the trace up to its monoidal structure, see
      :meth:`bang_trace`,
    * each of :meth:`reflexive_tensor`, :meth:`reflexive_unit` and
      :meth:`reflexive_bang` is a section into ``U`` and a retraction out of
      it, whose composite is the identity, see :meth:`retract`.

    It is where :mod:`~discopy.linear` and :mod:`~discopy.feedback` meet,
    neither of which imports the other: the geometry of interaction of
    :mod:`~discopy.interaction`. No free GoI situation is implemented.
    """
    @classmethod
    @abstractmethod
    def colaxator(cls, x: C0 | None = None, y: C0 | None = None) -> C1:
        """
        The inverse ``!(x @ y) -> !x @ !y`` of the :meth:`laxator`, or of its
        unit when given no object, to be instantiated: ``T`` is strong
        monoidal.

        Parameters:
            x : The object on the left.
            y : The object on the right.
        """

    @classmethod
    @abstractmethod
    def reflexive(cls) -> C0:
        """ The reflexive object ``U``, to be instantiated. """

    @classmethod
    @abstractmethod
    def reflexive_tensor(cls) -> tuple[C1, C1]:
        """
        The section ``U @ U -> U`` and the retraction ``U -> U @ U``, to be
        instantiated.
        """

    @classmethod
    @abstractmethod
    def reflexive_unit(cls) -> tuple[C1, C1]:
        """
        The section ``Ty() -> U`` and the retraction ``U -> Ty()``, to be
        instantiated.
        """

    @classmethod
    @abstractmethod
    def reflexive_bang(cls) -> tuple[C1, C1]:
        """
        The section ``!U -> U`` and the retraction ``U -> !U``, to be
        instantiated.
        """

    @classmethod
    def retract(cls, section: C1, retraction: C1) -> Equation:
        """
        The section then the retraction is the identity on the domain of the
        section, which is a retract of its codomain.

        Parameters:
            section : The morphism into the bigger object.
            retraction : The morphism out of it.
        """
        return cls.Equation(
            section >> retraction, cls.id(section.dom))

    @axiom
    def laxator_inverse[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], Bang[C1, Y]],
                      Tensor[Bang[C1, X], Bang[C1, Y]]]]:
        """ The colaxator is a retraction of the laxator. """
        return cls.retract(cls.laxator(x, y), cls.colaxator(x, y))

    @axiom
    def colaxator_inverse[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Bang[C1, Tensor[X, Y]], Bang[C1, Tensor[X, Y]]]]:
        """ The laxator is a retraction of the colaxator. """
        return cls.retract(cls.colaxator(x, y), cls.laxator(x, y))

    @axiom
    def laxator_unit_inverse(cls) -> Equation[Hom[C1, Unit[C0], Unit[C0]]]:
        """ The unit of the colaxator is a retraction of the laxator's. """
        return cls.retract(cls.laxator(), cls.colaxator())

    @axiom
    def colaxator_unit_inverse(cls) -> Equation[Hom[
            C1, Bang[C1, Unit[C0]], Bang[C1, Unit[C0]]]]:
        """ The unit of the laxator is a retraction of the colaxator's. """
        return cls.retract(cls.colaxator(), cls.laxator())

    @axiom
    def bang_symmetry[X: Obj[C0], Y: Obj[C0]](
            cls, x: Var[C0, X], y: Var[C0, Y]
    ) -> Equation[Hom[C1, Tensor[Bang[C1, X], Bang[C1, Y]],
                      Bang[C1, Tensor[Y, X]]]]:
        """ The bang is symmetric monoidal: it sends the swap to the swap. """
        return cls.Equation(
            cls.swap(cls.banged(x), cls.banged(y)) >> cls.laxator(y, x),
            cls.laxator(x, y) >> cls.swap(x, y).bang())

    @axiom
    def bang_trace[Γ: Obj[C0], Δ: Obj[C0], M: Obj[C0]](
            cls, f: Hom[C1, Tensor[Γ, M], Tensor[Δ, M]], dom: Var[C0, Γ],
            cod: Var[C0, Δ], mem: Var[C0, M]
    ) -> Equation[Hom[C1, Bang[C1, Γ], Bang[C1, Δ]]]:
        """
        The bang of a trace is the trace over the bang of the memory of the
        bang conjugated by the laxator, ``T`` being a traced functor. The
        boundary is bound rather than sliced off ``f``, so that it holds of a
        category whose objects are not lists, e.g. pairs in ``Int``.
        """
        inside = cls.laxator(dom, mem) >> f.bang() >> cls.colaxator(cod, mem)
        return cls.Equation(
            f.trace(
                dom=dom, cod=cod, mem=mem
            ).bang(),
            inside.trace(
                dom=cls.banged(dom), cod=cls.banged(cod),
                mem=cls.banged(mem)))

    @axiom
    def reflexive_tensor_retract(cls) -> Equation[Hom[
            C1, Tensor[Reflexive[C1], Reflexive[C1]],
            Tensor[Reflexive[C1], Reflexive[C1]]]]:
        """ ``U @ U`` is a retract of ``U``. """
        return cls.retract(*cls.reflexive_tensor())

    @axiom
    def reflexive_unit_retract(cls) -> Equation[Hom[C1, Unit[C0], Unit[C0]]]:
        """ The unit is a retract of ``U``. """
        return cls.retract(*cls.reflexive_unit())

    @axiom
    def reflexive_bang_retract(cls) -> Equation[Hom[
            C1, Bang[C1, Reflexive[C1]], Bang[C1, Reflexive[C1]]]]:
        """ ``!U`` is a retract of ``U``. """
        return cls.retract(*cls.reflexive_bang())


class CompactCategory[C0: Pregroup, C1: CompactCategory](
        RibbonCategory[C0, C1], ClosedSymmetricCategory[C0, C1]):
    """
    A compact category is a :class:`RibbonCategory` which is also a
    :class:`ClosedSymmetricCategory`, i.e. with cups, caps and swaps and where
    the twist is the identity. Its internal hom ``x ⊸ y`` is ``x* @ y``,
    so that evaluation and currying are cups and caps, as in a
    :class:`RigidCategory`.
    """
    @classmethod
    def twist(cls, dom: C0) -> C1:
        return cls.id(dom)

    currying_symmetry = ClosedSymmetricCategory.currying_symmetry.inapplicable(
        messages.COMPACT_EXPONENTIALS)

    @axiom
    def reidemeister_1_cap[X: Obj[C0]](
            cls, x: Var[C0, X]
    ) -> Equation[Hom[C1, Unit[C0], Tensor[R[X], X]]]:
        """ Reidemeister move 1 for caps. """
        return cls.Equation(
            cls.caps(x, x.r) >> cls.swap(x, x.r), cls.caps(x.r, x))

    @axiom
    def reidemeister_1_cup[X: Obj[C0]](
            cls, x: Var[C0, X]
    ) -> Equation[Hom[C1, Tensor[X, R[X]], Unit[C0]]]:
        """ Reidemeister move 1 for cups. """
        return cls.Equation(
            cls.swap(x, x.r) >> cls.cups(x.r, x), cls.cups(x, x.r))


class HypergraphCategory[C0: Pregroup, C1: HypergraphCategory](
        ClosedMarkovCategory[C0, C1], CompactCategory[C0, C1],
        ComarkovCategory[C0, C1]):
    """
    A hypergraph category is a symmetric category with a supply of spiders,
    i.e. special commutative Frobenius algebras on each objects.

    This makes it a :class:`CompactCategory`, a :class:`MarkovCategory` and
    a :class:`ComarkovCategory`, the Frobenius law and speciality
    identifying the comonoids with the monoids.
    """
    @classmethod
    @abstractmethod
    def spiders(cls, n_legs_in: int, n_legs_out: int, typ: C0) -> C1:
        """
        The spiders on a given type with ``n_legs_in`` and ``n_legs_out``.

        Parameters:
            n_legs_in : The number of legs in for each spider.
            n_legs_out : The number of legs out for each spider.
            typ : The type of the spiders.
        """

    @axiom
    def spider_fusion[X: Atom[C0], M: Nat, N: Nat](
            cls, x: Var[C0, X], m: Var[int, M], n: Var[int, N]
    ) -> Equation[Hom[C1, Repeat[X, M], Repeat[X, N]]]:
        """ Two spiders connected by a leg fuse into one. """
        return cls.Equation(
            cls.spiders(m, 1, x) >> cls.spiders(1, n, x),
            cls.spiders(m, n, x))

    @axiom
    def spider_specialness[X: Atom[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, X, X]]:
        """ Splitting a wire then merging it back is the identity. """
        return cls.Equation(
            cls.spiders(1, 2, x) >> cls.spiders(2, 1, x), cls.id(x))

    @axiom
    def spider_commutativity[X: Atom[C0]](
            cls, x: Var[C0, X]) -> Equation[Hom[C1, Tensor[X, X], X]]:
        """ Spiders do not see the order of their legs. """
        merge = cls.spiders(2, 1, x)
        return cls.Equation(cls.swap(x, x) >> merge, merge)

    @axiom
    def spider_delay[X: Atom[C0], M: Nat, N: Nat](
            cls, x: Var[C0, X], m: Var[int, M], n: Var[int, N]
    ) -> Equation[Hom[C1, Delay[C1, Repeat[X, M]], Delay[C1, Repeat[X, N]]]]:
        """
        The delay preserves the spiders, i.e. it is a hypergraph functor:
        the free delay does, so does the identity delay of a semantic
        category, and so must any other delay it chooses.
        """
        return cls.Equation(
            cls.spiders(m, n, x).delay(),
            cls.spiders(m, n, cls.id(x).delay().dom))

    @rule
    def spider[X: Atom[C0], M: Nat, N: Nat](
            cls, x: Var[C0, X], m: Var[int, M], n: Var[int, N]
    ) -> Hom[C1, Repeat[X, M], Repeat[X, N]]:
        """ The spider of an atom, ``X ** m -> X ** n``. """
        return cls.spiders(m, n, x)

    @classmethod
    def cospan(cls, left: Sequence[int], right: Sequence[int],
               apexes: Sequence[C0]) -> C1:
        """
        Merge the inputs into the ``apexes`` then copy them out, so that
        input ``i`` goes to ``apexes[left[i]]`` and output ``j`` reads
        ``apexes[right[j]]``, see :class:`~discopy.python.finset.Cospan`: the
        permutation that gathers the inputs of each object, one spider on
        each object, then the permutation that scatters its outputs.

        Parameters:
            left : The object of ``apexes`` that each input goes to.
            right : The object of ``apexes`` that each output reads.
            apexes : The objects of the apex.
        """
        from discopy.python.finset import Function
        apexes = list(apexes)
        n = Nat(len(apexes))
        ins, gather = Function(
            list(left), Nat(len(left)), n).factorise()
        outs, scatter = Function(
            list(right), Nat(len(right)), n).factorise()
        spiders = list(map(cls.spiders, ins, outs, apexes))\
            or [cls.id(cls.ob())]
        return cls.permutation(gather.dagger(), [apexes[k] for k in left])\
            >> spiders[0].tensor(*spiders[1:]) >> cls.permutation(
                scatter, [x for x, n in zip(apexes, outs) for _ in range(n)])

    @classmethod
    def from_cospan(cls, apex: C0, left: Sequence[int], right: Sequence[int]
                    ) -> C1:
        """
        The cospan on the atomic objects of ``apex`` by :meth:`cospan`; a
        free category overrides it with a native box, see
        :meth:`~discopy.frobenius.Diagram.from_cospan`.
        """
        return cls.cospan(
            left, right, [apex[i:i + 1] for i in range(len(apex))])
