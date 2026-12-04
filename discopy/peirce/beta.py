"""
Peirce's beta graphs: first-order logic as the calculus of neo-Peircean
relations (NPR) of :cite:t:`BonchiEtAl24`, two cartesian bicategories on the
same objects, white and black, as :mod:`~discopy.frobenius` diagrams with
every wire coloured by its region.

Peirce's lines of identity are the white spiders. The black structure is the
white one seen through a cut: the black copy is ``~copy``, the black
composition :meth:`alpha.Diagram.relative_sum` and the black tensor
:meth:`alpha.Diagram.par`. A :class:`Model` is a functor into
:class:`~discopy.tensor.Tensor` of ``bool``.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Diagram
    Box
    Spider
    Swap
    Cut
    Functor
    Model
    Sort
    Exp
    Syntax
    Formula
    Constant
    Variable
    Application
    Lambda
    Kappa

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        Forall
        Exists
        Eq
        quantifier

.. autodata:: Prop

Example
-------
A relation ``R`` on a set of two elements, its complement, union and
intersection with its converse, its relative sum with itself:

>>> x = Ty("x")
>>> R = Box("R", x, x)
>>> M = Model(ob={"x": 2}, ar={"R": [[True, False], [True, True]]})
>>> M(R).array.astype(int).tolist()
[[1, 0], [1, 1]]
>>> M(~R).array.astype(int).tolist()
[[0, 1], [0, 0]]
>>> M(R & R[::-1]).array.astype(int).tolist()
[[1, 0], [0, 1]]
>>> M(R | R[::-1]).array.astype(int).tolist()
[[1, 1], [1, 1]]
>>> M(R.relative_sum(R)).array.astype(int).tolist()
[[1, 1], [1, 1]]

Each dunder is the relation of its definition, in every model of 1 to 3
elements, on all their relations for one and two elements, a sample for
three:

>>> from itertools import product
>>> import numpy as np
>>> S = Box("S", x, x)
>>> for n in (1, 2, 3):
...     relations = list(product((0, 1), repeat=n * n))[::1 if n < 3 else 17]
...     for r, s in zip(relations, reversed(relations)):
...         M = Model(ob={"x": n}, ar={"R": r, "S": s})
...         rel = lambda d: M(d).array.reshape(n, n)
...         r, s = rel(R), rel(S)
...         assert (rel(~R) == ~r).all()
...         assert (rel(R & S) == (r & s)).all()
...         assert (rel(R | S) == (r | s)).all()
...         assert (rel(R >> S) == (r @ s > 0)).all()
...         assert (rel(R.relative_sum(S)) == ~(~r @ ~s > 0)).all()
...         assert (rel(R[::-1]) == r.T).all()

The double cut is the identity in every model of 1 to 3 elements, on every
relation of each:

>>> for n in (1, 2, 3):
...     for r in product((0, 1), repeat=n * n):
...         M = Model(ob={"x": n}, ar={"R": r})
...         assert M(~~R) == M(R)

Axioms
------
The axioms of NPR, Fig. 9 of :cite:t:`BonchiEtAl24`, are stated on
:class:`Model` as inclusions of relations, each one a cell of the property
matrix, checked on the boxes ``a``, ``b``, ``c``, ``d`` of type ``x → x``:
every relation of that type is the image of a box in some model, so
quantifying over models of the boxes is quantifying over the relations the
axioms of the paper quantify over, at the types ``n = m = 1``.
"""

from __future__ import annotations

from inspect import signature
from typing import Callable, Self

from discopy import frobenius, hypergraph, monoidal, testable
from discopy.peirce import alpha
from discopy.peirce.alpha import white
from discopy.tensor import Tensor
from discopy.testable import Equation, Inequation, Testable, axiom
from discopy.utils import category, export


class Wire(frobenius.Wire):
    """
    A beta wire is a frobenius wire on one region, :data:`white` by default.

    >>> assert Wire("x").dom == Wire("x").cod == white
    """
    def __init__(self, name: str, z: int = 0, dom=white, cod=None,
                 **params):
        super().__init__(name, z, dom=dom, cod=dom if cod is None else cod,
                         **params)


@category
class Ty(frobenius.Ty):
    """
    A beta type is a frobenius type of :class:`Wire`, the empty one on the
    :data:`white` region by default.

    >>> assert Ty("x", "y") == Ty(Wire("x"), Wire("y"))
    >>> assert Ty().dom == Ty().cod == white
    >>> from discopy.peirce.alpha import black
    >>> assert Ty(dom=black).cod == black == Ty(cod=black).dom
    """
    Atom = Wire
    typeparams = classmethod(alpha.Ty.typeparams.__func__)

    def __init__(self, *inside, dom=None, cod=None, **params):
        if not inside and not params.get("inside"):
            dom = (white if cod is None else cod) if dom is None else dom
            cod = dom if cod is None else cod
        super().__init__(*inside, dom=dom, cod=cod, **params)


@category
class Diagram(alpha.Diagram, frobenius.Diagram):
    """
    A beta diagram is a frobenius diagram with coloured wires, the dunders
    of :class:`alpha.Diagram` lifted from propositions to relations.

    >>> x = Ty("x")
    >>> R, S = Box("R", x, x), Box("S", x, x)
    >>> assert R & S == Spider(1, 2, x) >> R @ S >> Spider(2, 1, x)
    >>> assert R | S == ~(~R & ~S) and R.relative_sum(S) == ~(~R >> ~S)
    """
    ob = Ty
    Trace = classmethod(frobenius.Diagram.dual_trace.__func__)

    @classmethod
    def Equation(cls, *terms: Diagram) -> testable.Equation:
        """
        The equation of a law, compared up to the hypergraphs of its terms
        with their colours forgotten, see :meth:`uncoloured`: a hypergraph
        has no coloured wire, and the colours of a term are those of its
        boundary, each cut swapping them.

        >>> x = Ty("x")
        >>> R = Box("R", x, x)
        >>> assert Diagram.Equation(R @ x >> x @ R, x @ R >> R @ x)
        >>> assert not Diagram.Equation(~R, R)
        """
        return frobenius.Equation(*terms).modulo(cls.up_to)

    def up_to(self) -> hypergraph.Hypergraph | frozenset:
        """
        The term a law compares a diagram as: the hypergraph of its
        :meth:`uncoloured` diagram, the multiset of them for a sum.

        >>> x = Ty("x")
        >>> R = Box("R", x, x)
        >>> assert (R @ x >> x @ R).up_to() == (x @ R >> R @ x).up_to()
        """
        return frobenius.Equation.up_to(self.uncoloured())

    def uncoloured(self) -> frobenius.Diagram:
        """
        The frobenius diagram with the colours forgotten, each cut a bubble.

        >>> x = Ty("x")
        >>> assert Box("R", x, x).uncoloured() == frobenius.Box(
        ...     "R", frobenius.Ty("x"), frobenius.Ty("x"))
        """
        def ob_map(typ):
            return frobenius.Ty(*(
                frobenius.Wire(wire.name, wire.z) for wire in typ.inside))

        def ar_map(box):
            return frobenius.Box(
                box.name, functor(box.dom), functor(box.cod), data=box.data)
        functor = frobenius.Functor(
            ob_map, ar_map, dom=self.ar, cod=frobenius.Diagram,
            colour_map=lambda _: None)
        return functor(self)

    def conjunction(self, other: Diagram) -> Diagram:
        """
        The juxtaposition of two parallel relations in their region: copy,
        then both, then co-copy, their intersection in the white region and
        their union in the black one.

        >>> x = Ty("x")
        >>> R, S = Box("R", x, x), Box("S", x, x)
        >>> assert R.conjunction(S) == R & S
        """
        return self.spiders(1, 2, self.dom) >> self @ other\
            >> self.spiders(2, 1, self.cod)


for law in ("str_transparency", "yanking", "scalar_sliding"):
    setattr(Diagram, law, getattr(Diagram, law).modulo(Diagram.up_to))


@Diagram.extend
class Box(frobenius.Box, Diagram):
    """
    A beta box is a relation symbol, globular: its colour its region's. A
    relation need be neither total nor a function, so a box is neither
    deterministic nor affine unless it says so.

    >>> x = Ty("x")
    >>> assert not Box("R", x, x).is_deterministic
    >>> assert not Box("R", x, x).is_affine
    """
    # pylint: disable-next=too-many-arguments  # declares two flags
    def __init__(self, name: str, dom, cod, *, is_deterministic=False,
                 is_affine=False, **params):
        super().__init__(name, dom, cod, is_deterministic=is_deterministic,
                         is_affine=is_affine, **params)


@Diagram.extend
class Spider(frobenius.Spider, Box):
    """
    A beta spider is a frobenius spider on a coloured wire.

    >>> x = Ty("x")
    >>> assert Spider(1, 2, x).negative().colour == alpha.black
    """


@Diagram.extend
class Cut(alpha.Cut, Box):
    """
    A beta cut is an :class:`alpha.Cut` around a frobenius diagram.

    >>> x = Ty("x")
    >>> assert (~Box("R", x, x)).arg == Box("R", x, x).negative()
    >>> assert not (~Box("R", x, x)).is_deterministic
    """
    # pylint: disable-next=too-many-arguments  # declares two flags
    def __init__(self, arg, dom=None, cod=None, *, is_deterministic=False,
                 is_affine=False, **params):
        super().__init__(arg, dom=dom, cod=cod,
                         is_deterministic=is_deterministic,
                         is_affine=is_affine, **params)


Id = Diagram.id

x = Ty("x")
""" The sort the axioms are stated on. """

unit = Ty.id(white)
""" The unit type of the white region. """

a, b, c, d = (Box(name, x, x) for name in "abcd")
""" The boxes the axioms are stated on. """

copy, discard = Spider(1, 2, x), Spider(1, 0, x)
merge, start = Spider(2, 1, x), Spider(0, 1, x)
swap = Diagram.Swap(x, x)


def black_id(typ: monoidal.Ty) -> alpha.Diagram:
    """
    The black identity, the difference relation.

    >>> M = Model(ob={"x": 2})
    >>> M(black_id(x)).array.astype(int).tolist()
    [[0, 1], [1, 0]]
    """
    return ~Id(typ)


def linear_adjoint(diagram: alpha.Diagram) -> alpha.Diagram:
    """
    The linear adjoint of a relation, the complement of its converse.

    >>> assert linear_adjoint(a) == ~a[::-1]
    """
    return ~diagram[::-1]


class Model(alpha.Model, Testable):
    """
    A beta model is a model of the sort ``x`` of 1 to 3 elements, each box a
    relation, the axioms of NPR its laws.

    >>> M = Model(ob={"x": 2}, ar=dict.fromkeys("abcd", [1, 0, 1, 1]))
    >>> from discopy import peirce
    >>> assert eval(repr(M)) == M
    >>> assert Model.copy_naturality(M) and Model.linear_distributivity_left(M)
    """
    # pylint: disable=unused-argument  # a law quantifies over models
    diagram = Diagram

    @classmethod
    def strategy(cls, sizes: tuple[int, ...] = (1, 2, 3)):
        """
        Generate a model of the sort ``x`` of a size in ``sizes``, each of
        the boxes ``a``, ``b``, ``c``, ``d`` a relation of ``x``.

        >>> from hypothesis import find
        >>> M = find(Model.strategy(sizes=(2, )), lambda _: True)
        >>> assert M.ob == {"x": 2} and sorted(M.ar) == list("abcd")
        """
        from hypothesis import strategies as st

        def relations(n):
            relation = st.lists(st.booleans(), min_size=n * n, max_size=n * n)
            return st.fixed_dictionaries(
                dict.fromkeys("abcd", relation)).map(
                    lambda ar: cls(ob={"x": n}, ar=ar))
        return st.sampled_from(sizes).flatmap(relations)

    # Cartesian bicategory, white (Fig. 2).
    @axiom
    def copy_associativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(copy >> x @ copy), model(copy >> copy @ x))

    @axiom
    def copy_unitality(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(copy >> x @ discard), model(Id(x)))

    @axiom
    def copy_commutativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(copy >> swap), model(copy))

    @axiom
    def merge_associativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(x @ merge >> merge), model(merge @ x >> merge))

    @axiom
    def merge_unitality(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(x @ start >> merge), model(Id(x)))

    @axiom
    def merge_commutativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(swap >> merge), model(merge))

    @axiom
    def frobenius_law(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model(copy @ x >> x @ merge),
            model(x @ copy >> merge @ x))

    @axiom
    def speciality(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(copy >> merge), model(Id(x)))

    @axiom
    def discard_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(start >> discard), model(Id(unit)))

    @axiom
    def copy_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(merge >> copy), model(Id(x @ x)))

    @axiom
    def discard_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(discard >> start))

    @axiom
    def copy_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(copy >> merge))

    @axiom
    def copy_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(c >> copy), model(copy >> c @ c))

    @axiom
    def discard_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(c >> discard), model(discard))

    # Cocartesian bicategory, black (Fig. 3): the white laws through a cut,
    # the order reversed, the adjunctions named after their left adjoints.
    # As in Fig. 2 and 3, redundant on purpose: speciality implies one side
    # of its adjunction, copy_unit in white and black_merge_counit in black.
    @axiom
    def black_copy_associativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model((~copy).relative_sum(black_id(x).par(~copy))),
            model((~copy).relative_sum((~copy).par(black_id(x)))))

    @axiom
    def black_copy_unitality(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model((~copy).relative_sum(black_id(x).par(~discard))),
            model(black_id(x)))

    @axiom
    def black_copy_commutativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(model((~copy).relative_sum(~swap)), model(~copy))

    @axiom
    def black_merge_associativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model(black_id(x).par(~merge).relative_sum(~merge)),
            model((~merge).par(black_id(x)).relative_sum(~merge)))

    @axiom
    def black_merge_unitality(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model(black_id(x).par(~start).relative_sum(~merge)),
            model(black_id(x)))

    @axiom
    def black_merge_commutativity(cls, model: Self) -> Equation[Tensor]:
        return Equation(model((~swap).relative_sum(~merge)), model(~merge))

    @axiom
    def black_frobenius_law(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model((~copy).par(black_id(x)).relative_sum(
                black_id(x).par(~merge))),
            model(black_id(x).par(~copy).relative_sum(
                (~merge).par(black_id(x)))))

    @axiom
    def black_speciality(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model((~copy).relative_sum(~merge)),
            model(black_id(x)))

    @axiom
    def black_start_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model((~discard).relative_sum(~start)),
            model(black_id(x)))

    @axiom
    def black_merge_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model((~copy).relative_sum(~merge)),
            model(black_id(x)))

    @axiom
    def black_start_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(black_id(unit)),
            model((~start).relative_sum(~discard)))

    @axiom
    def black_merge_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(black_id(x).par(black_id(x))),
            model((~merge).relative_sum(~copy)))

    @axiom
    def black_copy_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model((~copy).relative_sum(c.par(c))),
            model(c.relative_sum(~copy)))

    @axiom
    def black_discard_naturality(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~discard), model(c.relative_sum(~discard)))

    # Linear bicategory (Fig. 4).
    @axiom
    def linear_distributivity_left(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a >> b.relative_sum(c)),
            model((a >> b).relative_sum(c)))

    @axiom
    def linear_distributivity_right(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.relative_sum(b) >> c),
            model(a.relative_sum(b >> c)))

    @axiom
    def swap_white_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model(swap.relative_sum(~swap)))

    @axiom
    def swap_white_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~swap >> swap), model(black_id(x @ x)))

    @axiom
    def swap_black_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model((~swap).relative_sum(swap)))

    @axiom
    def swap_black_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(swap >> ~swap), model(black_id(x @ x)))

    @axiom
    def box_white_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(Id(x)),
            model(c.relative_sum(linear_adjoint(c))))

    @axiom
    def box_white_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(linear_adjoint(c) >> c), model(black_id(x)))

    @axiom
    def box_black_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(Id(x)),
            model((~c).relative_sum(linear_adjoint(~c))))

    @axiom
    def box_black_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(linear_adjoint(~c) >> ~c), model(black_id(x)))

    @axiom
    def white_par_identity(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model(Id(x).par(Id(x))))

    @axiom
    def black_tensor_identity(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(black_id(x) @ black_id(x)),
            model(black_id(x @ x)))

    @axiom
    def white_linear_strength_left(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.relative_sum(b) @ c.relative_sum(d)),
            model((a @ c).relative_sum(b.par(d))))

    @axiom
    def black_linear_strength_left(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.par(c) >> b @ d),
            model((a >> b).par(c >> d)))

    @axiom
    def white_linear_strength_right(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a.relative_sum(b) @ c.relative_sum(d)),
            model(a.par(c).relative_sum(b @ d)))

    @axiom
    def black_linear_strength_right(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(a @ c >> b.par(d)),
            model((a >> b).par(c >> d)))

    # First order bicategory: linear adjunctions and Frobenius (Fig. 5).
    @axiom
    def copy_black_merge_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(copy.relative_sum(~merge)))

    @axiom
    def copy_black_merge_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~merge >> copy), model(black_id(x @ x)))

    @axiom
    def discard_black_start_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model(discard.relative_sum(~start)))

    @axiom
    def discard_black_start_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~start >> discard), model(black_id(unit)))

    @axiom
    def black_copy_merge_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model((~copy).relative_sum(merge)))

    @axiom
    def black_copy_merge_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(merge >> ~copy), model(black_id(x @ x)))

    @axiom
    def black_discard_start_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x)), model((~discard).relative_sum(start)))

    @axiom
    def black_discard_start_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(start >> ~discard), model(black_id(unit)))

    @axiom
    def merge_black_copy_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model(merge.relative_sum(~copy)))

    @axiom
    def merge_black_copy_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~copy >> merge), model(black_id(x)))

    @axiom
    def start_black_discard_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(unit)), model(start.relative_sum(~discard)))

    @axiom
    def start_black_discard_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(~discard >> start), model(black_id(x)))

    @axiom
    def black_merge_copy_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(Id(x @ x)), model((~merge).relative_sum(copy)))

    @axiom
    def black_merge_copy_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(copy >> ~merge), model(black_id(x)))

    @axiom
    def black_start_discard_unit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(
            model(Id(unit)),
            model((~start).relative_sum(discard)))

    @axiom
    def black_start_discard_counit(cls, model: Self) -> Inequation[Tensor]:
        return Inequation(model(discard >> ~start), model(black_id(x)))

    @axiom
    def linear_frobenius_black_white(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model((~copy) @ x >> x @ merge),
            model(x @ copy >> (~merge) @ x))

    @axiom
    def linear_frobenius_white_black(cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model(copy @ x >> x @ ~merge),
            model(x @ ~copy >> merge @ x))

    @axiom
    def black_linear_frobenius_white_black(
            cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model(copy.par(black_id(x)).relative_sum(black_id(x).par(~merge))),
            model(black_id(x).par(~copy).relative_sum(merge.par(black_id(x)))))

    @axiom
    def black_linear_frobenius_black_white(
            cls, model: Self) -> Equation[Tensor]:
        return Equation(
            model((~copy).par(black_id(x)).relative_sum(
                black_id(x).par(merge))),
            model(black_id(x).par(copy).relative_sum(
                (~merge).par(black_id(x)))))

    # De Morgan through the cut.
    @axiom
    def double_cut(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(~~c), model(c))

    @axiom
    def de_morgan(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(~(a & b)), model(~a | ~b))

    @axiom
    def cut_complement(cls, model: Self) -> Equation[Tensor]:
        return Equation(model(~c), model(c.negative()))


@category
class Sort(alpha.Sort):
    """
    A beta sort is an :class:`alpha.Sort` whose terms are beta formulas,
    with quantifiers and equality: ``T.forall(f)`` and ``T.exists(f)`` are
    ``Forall(T)(f)`` and ``Exists(T)(f)``.

    >>> X = Sort("X")
    >>> P = (X >> Prop)("P")
    >>> assert X.forall(lambda y: P(y)) == Forall(X)(lambda y: P(y))
    >>> assert X.exists(lambda y: P(y)) == Exists(X)(lambda y: P(y))
    """
    def forall(self, function: Callable) -> Formula:
        """ The universal quantification of a function, ``Forall(T)(f)``. """
        return Forall(self)(function)

    def exists(self, function: Callable) -> Formula:
        """ The existential quantification of a function, ``Exists(T)(f)``. """
        return Exists(self)(function)


class Exp(alpha.Exp):
    """ The exponential of two beta sorts, ``X >> Y``. """
    ob = Sort


@category
class Syntax(alpha.Syntax):
    """
    The closed Markov diagrams of beta sorts, see :class:`alpha.Syntax`.

    >>> assert isinstance(Prop("p").eval(), Syntax)
    """
    ob = Sort


Sort.Under = Sort.Over = staticmethod(Exp)


class Formula(alpha.Formula):
    """
    A beta formula is an :class:`alpha.Formula` with the quantifiers
    ``Forall(T)`` and ``Exists(T)`` of type ``(T >> Prop) >> Prop`` and
    equality ``Eq(T)`` of type ``T >> (T >> Prop)``, for any sort ``T``: a
    sort of individuals for first-order logic, ``X >> Prop`` and above for
    higher-order logic, evaluated on all the subsets.

    >>> X = Sort("X")
    >>> R, S = (X >> (X >> Prop))("R"), (X >> Prop)("S")
    >>> formula = Forall(X)(lambda y: R(y, y) & ~S(y))
    >>> print(formula)
    Forall(X)(lambda y: R(y, y) & ~S(y))
    >>> print(formula.to_latex())
    \\forall y.\\, R(y, y) \\wedge \\neg S(y)
    >>> M = Model(ob={"X": 2}, ar={"R": [1, 0, 0, 1], "S": [0, 0]})
    >>> assert formula.eval(M) == M(formula.to_diagram())
    >>> assert formula.eval(M).array.all()

    Higher order is the same syntax, here comprehension on a set of two:

    >>> P = Variable("P", X >> Prop)
    >>> comprehension = Forall(X >> Prop)(lambda P: Exists(X >> Prop)(
    ...     lambda Q: Forall(X)(lambda y: Iff(Q(y), ~P(y)))))
    >>> M = Model(ob={"X": 2})
    >>> assert comprehension.eval(M).array.all()
    >>> assert M(comprehension.to_diagram()).array.all()

    A diagram reads back as a formula, see :meth:`Diagram.to_formula`:

    >>> x = Ty("X")
    >>> d = Box("R", x, x) & Box("R", x, x)[::-1]
    >>> print(d.to_formula())
    X(lambda x0: X(lambda x1: R(x0, x1) & R(x1, x0)))
    """
    functor, ob = Syntax.Functor.id(Syntax), Sort


@Sort.extend
class Constant(Formula, alpha.Constant):
    """ A constant of a beta formula, e.g. a predicate or a quantifier. """


@Sort.extend
class Variable(Formula, alpha.Variable):
    """ A variable of a beta formula. """


@Sort.extend
class Application(Formula, alpha.Application):
    """ The application of a beta formula to another. """


@Sort.extend
class Lambda(Formula, alpha.Lambda):
    """
    The abstraction of a variable in a beta formula.

    >>> assert isinstance(Sort()(lambda: Prop(lambda p: ~p)), Lambda)
    """


@Sort.extend
class Kappa(Formula):
    """
    The outermost abstraction of a variable in a beta formula.

    >>> assert isinstance(Prop(lambda p: ~p), Kappa)
    """


Prop = Sort("Prop")
""" The sort of truth values. """

Top, Bottom, Not, And, Or, Implies, Iff = map(
    Formula.logical, alpha.CONNECTIVES)


def quantifier(name: str, *types: Sort) -> Formula | Callable:
    """
    The quantifier ``name`` of a sort, or of several sorts the function that
    binds one variable of each, the first one outermost.

    >>> X, Y = Sort("X"), Sort("Y")
    >>> R = (X >> (Y >> Prop))("R")
    >>> assert quantifier("Forall", X, Y)(lambda x, y: R(x, y))\\
    ...     == Forall(X)(lambda x: Forall(Y)(lambda y: R(x, y)))
    """
    if len(types) == 1:
        return Formula.logical(name, types[0])

    def bind(function):
        names = list(signature(function).parameters)
        if len(names) != len(types):
            raise TypeError(
                f"Expected a function of {len(types)} variables.")
        variables = [Variable(n, typ) for n, typ in zip(names, types)]
        result = function(*variables)
        for var in reversed(variables):
            result = Formula.logical(name, var.cod)(Lambda(var, result))
        return result
    return bind


def Forall(*types: Sort) -> Formula | Callable:  # noqa: N802
    """
    The universal quantifier of a sort ``T``, a constant of type
    ``(T >> Prop) >> Prop``, or of several sorts, see :func:`quantifier`.

    >>> X = Sort("X")
    >>> assert Forall(X).cod == (X >> Prop) >> Prop
    """
    return quantifier("Forall", *types)


def Exists(*types: Sort) -> Formula | Callable:  # noqa: N802
    """
    The existential quantifier of a sort ``T``, a constant of type
    ``(T >> Prop) >> Prop``, or of several sorts, see :func:`quantifier`.

    >>> X, Y = Sort("X"), Sort("Y")
    >>> print(Exists(X, Y)(lambda u, v: Eq(u, u)))
    Exists(X)(lambda u: Exists(Y)(lambda v: Eq(u, u)))
    """
    return quantifier("Exists", *types)


def Eq(*args: Sort | Formula) -> Formula:  # noqa: N802
    """
    Equality of a sort ``T``, a constant of type ``T >> (T >> Prop)``, or of
    two terms ``Eq(x, y)``, which is ``Eq(x.cod)(x)(y)``.

    >>> X = Sort("X")
    >>> u, v = Variable("u", X), Variable("v", X)
    >>> assert Eq(u, v) == Eq(X)(u)(v) and Eq(X).cod == X >> (X >> Prop)
    """
    if len(args) == 1 and isinstance(args[0], Sort):
        return Formula.logical("Eq", args[0])
    return Formula.logical("Eq", args[0].cod)(*args)


Formula.diagram, Diagram.formula = Diagram, Formula

export(__name__)
