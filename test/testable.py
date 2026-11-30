""" DisCoPy's property-testing module in action. """

import pickle
import sys
from typing import Self, TypeVar

from hypothesis import Phase, find, settings
from hypothesis import strategies as st
from hypothesis.errors import NoSuchExample
from pytest import mark, raises, warns

from discopy import braided, cat, monoidal, rigid, testable
from discopy.abc import Category, ColouredMonoid, Group, MonoidalCategory, Nat
from discopy.testable import (
    L, R, Atom, Axiom, AxiomFailure, Equation, Equivalence, Hom, Obj, Over,
    Related, Repeat, Tensor, Testable, TestableGeneric, Under, Unit, Var,
    axiom, inhabits, position, substitute)
from discopy.cat import Arrow, Box, Functor, Ob
from discopy.monoidal import Ty


class ParityEquation(Equation):
    """ An equation between integers which holds up to their parity. """

    up_to = staticmethod(lambda n: n % 2)


class Parity(int, Equivalence):
    """ An integer up to parity, an equivalence relation besides equality. """

    Equation = ParityEquation

    @classmethod
    def strategy(cls, **params):
        """ Generate an integer, no strategy being enrolled from a test. """
        return st.integers().map(cls)

    @classmethod
    def related(cls, **params):
        """ Generate an integer, another of the same parity and any third. """
        return st.tuples(st.integers(), st.integers(), st.integers()).map(
            lambda triple: (
                cls(triple[0]), cls(triple[0] + 2 * triple[1]),
                cls(triple[2])))


@axiom
def trivial[A: Obj[Ob], B: Obj[Ob]](
        cls, f: Hom[Self, A, B]) -> Equation[Self]:
    """ Every arrow is an identity, which a box refutes. """
    return Equation(f, cls.id(f.dom))


def test_Equivalence():
    assert Parity.equivalent(Parity(1), Parity(3), Parity(-5))
    assert not Parity.equivalent(Parity(1), Parity(2))
    assert Parity.reflexivity(Parity(2))
    assert Parity.symmetry(Related[Parity]((1, 3, 4)))
    assert Parity.transitivity(Related[Parity]((1, 3, 5)))
    assert Parity.transitivity(Related[Parity]((1, 3, 4)))
    assert not Parity.transitivity(Related[Parity]((1, 2, 3)))
    assert find(Related[Parity].strategy(), lambda t: t[2] % 2 == 1)[2] % 2
    with raises(ValueError):
        Related[Parity]((1, 3))
    arguments = find(
        Parity.transitivity.arguments(), lambda arguments: True)
    assert isinstance(arguments["terms"], Related[Parity])


def test_failing_when_the_terms_do_not_build():
    class Refusing(Arrow):
        @axiom
        def refusing(cls, f: Self) -> Equation:
            raise ValueError("No terms.")
        refusing = refusing.failing("Declared broken.")

    with raises(AxiomFailure) as error:
        Refusing.refusing(f=Arrow.id(Ob('x')))
    assert isinstance(error.value.equation, ValueError)


def test_axiom_failure_message_is_the_reason():
    f = Box('f', Ob('x'), Ob('x'))
    with raises(AxiomFailure) as error:
        trivial.bind(Arrow).failing("A box is no identity.")(f=f)
    restored = pickle.loads(pickle.dumps(error.value))
    assert str(error.value) == str(restored) == "A box is no identity."
    assert restored.equation.terms == error.value.equation.terms


def test_strategy():
    x, y = Ob('x'), Ob('y')
    find(Ob.strategy(), lambda ob: ob.name == "a")
    arrow = find(Arrow.search(dom=x, cod=y), lambda f: len(f) > 1)
    assert (arrow.dom, arrow.cod) == (x, y)
    identity = find(
        Arrow.search(within=Category), lambda f: not f.inside)
    assert identity == Arrow.id(identity.dom)
    assert find(Box.strategy(dom=x), lambda _: True).dom == x


def test_equation():
    f = Box('f', Ob('x'), Ob('x'))
    assert Equation(f, f, f).symbols == ("=", "=")
    with raises(ValueError):
        Equation(f, f, symbols=("=", "="))


def test_substitute_unhashable():
    """ A value that does not hash is never looked up in the scope. """
    A = TypeVar("A")
    unhashable = [Ty('x')]
    assert substitute(Var[list, A], {A: unhashable}).__args__ == (
        list, unhashable)


def test_position_of_a_group():
    """ The ``C1`` of a group is its arrows, as for any category. """
    assert position(Group.__type_params__[0], Group) == 1


def test_axiom_binding():
    assert repr(Axiom(lambda cls: NotImplemented)) == "Axiom(<lambda>)"
    assert eval(repr(Arrow.unitality)) == cat.Arrow.unitality
    assert hash(Arrow.unitality) == hash(eval(repr(Arrow.unitality)))
    assert Arrow.unitality != Functor.unitality
    with raises(TypeError):
        Axiom(lambda cls: NotImplemented)()
    with raises(TypeError):
        Axiom(lambda cls: NotImplemented).falsify()
    assert axiom(lambda cls: NotImplemented).bind(Arrow)() is NotImplemented
    box = Box('f', Ob('x'), Ob('y'))
    assert Arrow.unitality(f=box)
    broken = Arrow.unitality.weaken(max_leaves=1).failing("Declared broken.")
    assert broken.params == {"max_leaves": 1}
    assert broken(f=box)


def test_string_annotations():
    """ A law whose annotations are strings reads them as objects. """
    namespace = {}
    exec("from __future__ import annotations\n"
         "from discopy.testable import Equation, Hom, Obj\n"
         "def deferred[A: Obj[int]](cls, f: Hom[int, A, A])"
         " -> Equation[Hom[int, A, A]]: return NotImplemented", namespace)
    law = axiom(namespace["deferred"]).bind(Arrow)
    (A, ), annotations = law.function.__type_params__, law.annotations()
    assert annotations["f"] == Hom[int, A, A]
    assert annotations["return"] == Equation[Hom[int, A, A]]


def test_sequents():
    @axiom
    def law[X: Atom[Ty], Y: Obj[Ty], N: Nat](
            cls, x: Var[Ty, X], f: Hom[Self, X, Y], term: Self,
            n: Var[Nat, N]
    ) -> Equation[tuple[int, Var[Ty, X], bool, bool]]:
        """ Quantify over an atom, a morphism out of it, a term and a
        number. """
        return Equation(
            (len(x), f.dom, isinstance(term, cls),
             isinstance(n, Nat) and n.n <= 3),
            (1, x, True, True))

    bound = law.bind(monoidal.Diagram)
    scope, arguments = find(bound.sequents(), lambda _: True)
    assert set(arguments) == {"x", "f", "term", "n"} and bound(**arguments)
    assert inhabits(bound(**arguments), bound.output(scope))
    assert bound.canonical()


def test_formers():
    x, y = rigid.Ty('x'), rigid.Ty('y')
    assert Tensor[x, y] == x @ y and Unit[rigid.Ty] == rigid.Ty()
    assert (L[x], R[x]) == (x.l, x.r) and Repeat[x, 3] == x @ x @ x
    assert (Over[x, y], Under[y, x]) == (x << y, y >> x)
    f = rigid.Box('f', x, y)
    assert inhabits(f, Hom[rigid.Diagram, x, y])
    assert not inhabits(f, Hom[rigid.Diagram, y, x])
    assert not inhabits(Equation(f), Equation[Hom[rigid.Diagram, x, x]])


def test_classifiers():
    f = Box('f', Ob('x'), Ob('y'))
    broken = trivial.bind(Arrow).failing("Never holds.")
    with raises(AxiomFailure) as failure:
        broken(f=f)
    assert broken.broken and not failure.value.equation
    law = Arrow.unitality.inapplicable("No identities to cancel.")
    assert law() is NotImplemented
    assert law.__doc__ == "No identities to cancel."
    assert not law.applicable and Arrow.unitality.applicable
    assert Arrow.unitality.modulo(lambda term: term.dom)(f=f)


def test_rules():
    x, y = Ob('x'), Ob('y')
    f = Box('f', x, y)
    assert sorted(Arrow.rules) == ["ax", "cut"]
    assert Arrow.cut(f, f[::-1]) == f >> f[::-1] and Arrow.ax(x) == Arrow.id(x)
    assert (Arrow.cut.arity, Arrow.ax.arity) == (2, 0)
    assert monoidal.Diagram.mix.conclusion == (None, None)
    assert Arrow.ax.given(x, y) == {"X": y}
    assert braided.Diagram.braiding.given(braided.Ty('x', 'y')) == {}


def test_equation_symbols():
    x = Ob('x')
    f, g = Box('f', x, x), Box('g', x, x)
    assert Equation(f).symbols == ()
    assert Equation(f, g, symbol="<").symbols == ("<", )
    assert Equation(f, f, g).symbols == ("=", "=")
    with raises(ValueError):
        Equation(f, g, symbols=("=", "="))


def test_Equation_eq_and_repr():
    equation = Equation(1, 2, symbol="<")
    assert repr(equation) == "testable.Equation(1, 2, symbols=('<',))"
    assert eval(repr(equation), {"testable": testable}) == equation
    assert hash(Equation(1, 2, symbol="<")) == hash(equation)
    assert equation != Equation(1, 2) != Equation(2, 1)
    assert Equation(1, 3) != ParityEquation(1, 3)
    assert equation.modulo(abs) == equation.modulo(abs) != equation
    assert Equation(1, 3).modulo(lambda n: n % 2)\
        != Equation(1, 3).modulo(lambda n: n % 2)
    assert Equation([1], [1]) == Equation([1], [1]) != Equation([1], [2])


def test_weaken():
    law = rigid.Diagram.dagger_involution_monoidal
    assert law.params == {"within": MonoidalCategory}
    args = find(law.strategy(), lambda _: True, settings=settings(
        max_examples=1, database=None, phases=(Phase.generate, )))
    assert not any(
        isinstance(box, (rigid.Cup, rigid.Cap)) for box in args["f"].boxes)


def test_weaken_shape_of_self():
    from discopy.closed.monoidal import TermBase, Ty as Type
    x = Type("x")
    for law in (TermBase.symmetry, TermBase.alpha_renaming,
                TermBase.alpha_completeness):
        with raises(NoSuchExample):
            find(law.weaken(cod=x).strategy(),
                 lambda arguments: any(
                     term.cod != x for term in arguments["terms"]),
                 settings=settings(max_examples=50, database=None))


@mark.slow
def test_falsify():
    assert trivial.bind(Arrow).falsify()["f"].inside
    for law in (Arrow.unitality.failing("Declared broken."),
                Arrow.associativity):
        with raises(NoSuchExample):
            law.falsify(settings=settings(max_examples=50, database=None))


def test_failing_raises_only_on_a_counterexample():
    x = Ob('x')
    law = trivial.bind(Arrow)
    broken = law.failing("A box is no identity.")
    assert broken(f=Arrow.id(x))
    with raises(AxiomFailure) as failure:
        broken(f=Box('f', x, x))
    assert not failure.value.equation
    assert not law(**broken.falsify())
    assert Arrow.unitality.failing("Declared broken.")(f=Box('f', x, x))


def test_canonical():
    assert str(Arrow.associativity.canonical()) \
        == "Equation(f >> g >> h, f >> g >> h)"
    equation = rigid.Diagram.dagger_involution.canonical()
    assert equation.terms[1] == rigid.Box('f', rigid.Ty('A'), rigid.Ty('B'))


def test_falsify_refusal():
    @axiom
    def refusing(cls, f: Self) -> Equation[Self]:
        """ The terms build on an identity only, which a box refutes. """
        if f.inside:
            raise ValueError("Cannot build the terms.")
        return Equation(f, cls.id(f.dom))

    assert refusing.bind(Arrow).falsify()["f"].inside


def test_axioms_of_category():
    class Broken(Arrow):
        """ A category declaring an inherited law broken. """
        unitality = Arrow.unitality.failing("Never holds.")

    assert Broken.axioms["unitality"].broken
    assert not Arrow.axioms["unitality"].broken

    class Hidden(Arrow):
        """ Assigning a non-axiom over an inherited law drops it. """
        unitality = None

    assert "unitality" not in Hidden.axioms


def test_canonical_unnamed_objects():
    from discopy.neural.network import Network
    with raises(TypeError, match="no canonical instance"):
        Network.associativity.draw()


def test_matrix():
    assert monoidal.Diagram in Testable.enrolled()
    assert monoidal.Ty in Testable.enrolled()
    assert cat.FreeCategory not in Testable.enrolled()
    once = Testable.matrix(once=True)
    assert rigid.Diagram.dagger_involution in once
    assert cat.Arrow.dagger_involution in once
    assert rigid.Diagram.unitality not in once
    assert set(once) <= set(Testable.matrix())


def test_canonical_instances():
    """ Every law of a free category holds on its canonical instance unless
    declared broken, types included, so that a law that crashes on its own
    statement fails here before the property matrix ever searches for a
    counterexample. """
    for category in Testable.enrolled():
        if not category.__module__.startswith("discopy.") or getattr(
                sys.modules[category.__module__], category.__qualname__,
                None) is not category:
            continue  # a category a test or a doctest defines
        box = getattr(category, "Box", None)
        if box is None or not (issubclass(box, category)
                               or issubclass(category, ColouredMonoid)):
            continue  # a map, a hypergraph, a type of one colour or a test
        try:
            category.ob("A")
        except TypeError:
            continue  # objects that take no name, e.g. the shapes of networks
        for law in category.axioms.values():
            if law.broken or law.name == "str_transparency" and issubclass(
                    category, ColouredMonoid):
                continue  # a canonical type is coloured, which no str prints
            equation = law.canonical()
            assert equation is NotImplemented or equation, (category, law.name)


def test_extensional():
    from discopy.testable import Extensional, values
    from discopy.python import Function
    f, g = (Function(lambda x, k=k: x + k, int, int) for k in (1, 1))
    assert f != g and Extensional(f, g)
    assert Function.Equation(f >> Function.id(int), f)
    assert not Extensional(f, Function.id(int))
    with raises(TypeError):
        values(list)


def test_inequation():
    from discopy.matrix import Matrix
    from discopy.testable import Inequation
    R, S = Matrix[bool]([1, 0, 0, 0], 2, 2), Matrix[bool].id(2)
    assert Inequation(R, S) and Inequation(R, R) and not Inequation(S, R)
    assert Inequation(R >> R, R, S) and not Inequation(R, S, R)
    assert Inequation(S, R).modulo(lambda matrix: matrix.array.any())
    assert Inequation(1, 2) == eval(
        repr(Inequation(1, 2)), {"testable": testable})
    assert Inequation(1, 2) != Equation(1, 2)
    assert Inequation(1, 2).symbols == ("<=", )
    assert Equation(1, 2, symbol="<=") != Equation(1, 2)
    assert str(Inequation(1, 2)) == "Inequation(1, 2)"
    assert hash(Inequation(1, 2)) == hash(Inequation(1, 2))
    with raises(TypeError):
        bool(Inequation(1j, 2j))


def test_axiom_of_an_inequation():
    from discopy.matrix import Matrix
    from discopy.testable import Inequation

    @axiom
    def deflation(cls, f: Self) -> Inequation[Self]:
        """ Every relation is below the identity, which a full one is not. """
        return Inequation(f, cls.id(f.dom))

    law = deflation.bind(Matrix[bool])
    assert law(f=Matrix[bool]([1, 0, 0, 0], 2, 2))
    assert not law(f=Matrix[bool]([1, 1, 1, 1], 2, 2))
    with raises(AxiomFailure) as error:
        law.failing("A full relation is not below the identity.")(
            f=Matrix[bool]([1, 1, 1, 1], 2, 2))
    assert isinstance(error.value.equation, Inequation)
    full = Matrix[bool]([1, 1, 1, 1], 2, 2)
    assert inhabits(law(f=full), law.output({Self: Matrix[bool]}))
    assert not inhabits(Equation(full, full), Inequation[Matrix[bool]])
    assert not inhabits(law(f=full), Inequation[Matrix[int]])


def test_testable_generic():
    from discopy.kleisli import additive, Maybe, Powerset
    from discopy.utils import NamedGeneric
    for subclass in Testable.subclasses():
        if not subclass.__module__.startswith("discopy."):
            continue  # a class another test defines, e.g. test/utils.py's
        assert not issubclass(subclass, NamedGeneric)\
            or issubclass(subclass, TestableGeneric)
    assert additive.Channel[Maybe] not in Testable.enrolled()
    assert additive.Channel[Powerset] in Testable.enrolled()


def test_copying():
    x, y = Ob('x'), Ob('y')
    assert Arrow.copying(term=Box('f', x, y))
    assert "copying" in Arrow.axioms and "copying" in Ob.axioms


def test_str_transparency():
    from hypothesis.errors import Unsatisfiable
    from discopy import closed, monoidal
    x, y = monoidal.Ty('x'), monoidal.Ty('y')
    f = monoidal.Box('f', x, y)
    diagram = f @ x >> f[::-1] @ x
    assert monoidal.Diagram.str_environment(diagram)['f'] == f
    assert monoidal.Diagram.str_transparency(term=diagram)
    X, Y = closed.monoidal.Ty('X'), closed.monoidal.Ty('Y')
    assert closed.monoidal.TermBase.str_transparency(
        term=X(lambda v: (Y << X)('g')(v)))
    E = closed.markov.Ty('E')
    query = (E >> E)('query')
    assert closed.markov.TermBase.str_transparency(term=query(query(E('e'))))
    F = closed.markov.Ty('F')
    assert closed.markov.Ty.str_transparency(term=(E * F) >> E.product(F, E))
    U = closed.markov.Ty(closed.markov.Unitype())
    assert closed.markov.Ty.str_transparency(term=E.product(U) >> U)
    assert find(Box.strategy(), lambda _: True).name.isidentifier()
    for clash in [monoidal.Box('x', x, x), monoidal.Box('Id', x, x)]:
        with raises(NameError):
            monoidal.Diagram.str_environment(clash)
        with raises(Unsatisfiable):
            find(st.just(clash), lambda term: monoidal.Diagram
                 .str_transparency(term=term))


def test_environment_binds_numpy_scalar_types():
    """ A dtype numpy names reads back, after the package names, see #162. """
    import numpy as np
    from discopy import matrix, tensor
    box = tensor.Box[np.float32]('f', tensor.Dim(2), tensor.Dim(2), [1., 0, 0, 1])
    environment = type(box).environment()
    assert eval(repr(box), environment) == box
    assert environment['matrix'] is matrix and 'bool' not in environment


def test_legacy_factory():
    """ A ``*_factory`` written before slots still reads and assigns one. """
    from discopy import symmetric
    from discopy.utils import factory
    with warns(DeprecationWarning, match="symmetric.Diagram.Swap"):
        assert symmetric.Diagram.swap_factory is symmetric.Swap

    @factory
    class Recipe(symmetric.Diagram):
        pass

    class Step(symmetric.Box, Recipe):
        pass

    Recipe.box_factory = Step
    with warns(DeprecationWarning, match="assign .*Recipe.Box instead"):
        assert Recipe.Box is Step
    assert issubclass(Recipe.Swap, Step)


def test_constructors():
    from discopy import compact, feedback
    from discopy.linear import monoidal as linear
    from discopy.testable import Delay, L, Repeat, Tensor, Unit
    assert sorted(monoidal.Ty.constructors) == ["ax", "cut", "form_repeat"]
    assert {"form_l", "form_r", "form_over", "form_under", "form_delay"} <= set(
        compact.Ty.constructors)
    assert isinstance(compact.Ty.cut, Tensor)
    assert isinstance(compact.Ty.ax, Unit)
    assert isinstance(compact.Ty.form_l, L)
    assert isinstance(feedback.Ty.form_delay, Delay)
    assert isinstance(monoidal.Ty.form_repeat, Repeat)
    x, y = compact.Ty('x'), compact.Ty('y')
    assert compact.Ty.form_l(x @ y) == (x @ y).l
    assert compact.Ty.form_repeat(x, 0) == compact.Ty()
    assert compact.Ty.form_repeat(x, 2) == x @ x
    assert feedback.Ty.form_delay(feedback.Ty('x')) == feedback.Ty('x').delay()
    assert linear.Ty.form_bang(linear.Ty('x')) == linear.Ty('x').bang()
    assert "form_l" not in compact.Diagram.rules


def test_providers():
    from hypothesis import given
    from discopy.testable import PROVIDERS, Provider
    law, x = Arrow.unitality, Ob('x')
    f = Box('f', x, x)

    def sequents(declaration, given_, params):
        return st.just(({}, {"f": f})) if declaration == law else None
    PROVIDERS.append(Provider("fixed", sequents))
    try:
        assert law.provider()[0] == "fixed"
        assert Arrow.associativity.provider()[0] == "discopy"

        @given(law.arguments())
        def check(arguments):
            assert arguments == {"f": f}
        check()
    finally:
        PROVIDERS.pop()
    assert law.provider()[0] == "discopy"
