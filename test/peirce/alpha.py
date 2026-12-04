import operator
from itertools import product

from pytest import raises

from discopy.peirce.alpha import *
from discopy.tensor import Tensor
from discopy.utils import AxiomError

p, q = Box("p"), Box("q")


def test_colours():
    assert p.colour == white and p.negative().colour == black
    assert (~p).colour == white and (~p).arg == p.negative()
    assert p.negative().negative() == p and (~p).negative().colour == black


def test_cut_changes_colour():
    with raises(AxiomError):
        Cut(p, dom=p.dom, cod=p.cod)
    assert Cut(p.negative()) == ~p


def test_dunders():
    assert p & q == p @ q
    assert p | q == ~(~p & ~q)
    assert p.relative_sum(q) == ~(~p >> ~q)
    assert p.par(q) == ~(~p @ ~q)


def test_model():
    for P, Q in product((False, True), repeat=2):
        M = Model(ar={"p": P, "q": Q})
        truth = lambda d: bool(M(d).array.all())
        assert truth(p & q) == (P and Q) and truth(p | q) == (P or Q)
        assert truth(~p) == (not P) and truth(~~p) == P
        assert truth(p.negative()) == (not P)
        assert truth(p.relative_sum(q)) == truth(p.par(q)) == (P or Q)
        assert isinstance(M(p), Tensor)
    assert Model(ar={"p": True}) != Model(ar={"p": False})
    assert Model(ar={"p": 1, "q": 0}) == Model(ar={"q": 0, "p": 1})


def test_cut_checks_both_boundaries():
    with raises(AxiomError, match="changes the colour"):
        Cut(p.negative(), cod=p.negative().cod)


def test_black_connectives_add_no_cuts():
    P, Q = p.negative(), q.negative()
    assert P | Q == P @ Q and P.par(Q) == P @ Q and P.relative_sum(Q) == P >> Q
    assert P & Q == ~(~P | ~Q)
    for value_p, value_q in product((False, True), repeat=2):
        M = Model(ar={"p": value_p, "q": value_q})
        assert M(P & Q).array.all() == (not value_p and not value_q)
        assert M(P | Q).array.all() == (not value_p or not value_q)


def test_str_reads_back():
    for term in (~p, ~~p, ~(p @ q), p | q, (p | q).negative()):
        assert eval(str(term), type(term).str_environment(term)) == term
    assert str(~p) == "~p" and str(~~p) == "~~p"


def test_cut_fields():
    assert set((~p).to_tree()) == {"factory", "arg", "dom", "cod"}
    assert (~p).dagger() == ~p.dagger() and (~p).dagger().dagger() == ~p
    assert Cut(p.negative()).rebuild(args=(
        q.negative(), )) == ~q
    with raises(ValueError, match="commutes with the dagger"):
        Cut(p.negative(), is_dagger=True)


def test_types_are_empty():
    assert Ty() == Ty.id(white) != Ty.id(black)
    with raises(TypeError):
        Ty("x")


def test_model_needs_a_region():
    from discopy import monoidal
    with raises(ValueError, match="white or black"):
        Model()(Box("p", Ty.id(monoidal.Colour("red"))))


P, Q = Prop("p"), Prop("q")


def formulas():
    from hypothesis import strategies as st
    return st.recursive(
        st.sampled_from([P, Q, Prop("r"), Top, Bottom]),
        lambda inner: st.one_of(
            inner.map(operator.invert),
            *(st.builds(f, inner, inner) for f in (
                operator.and_, operator.or_, operator.xor,
                operator.le, operator.ge, Iff))),
        max_leaves=6)


def diagrams():
    from hypothesis import strategies as st
    white_diagrams = st.recursive(
        st.sampled_from([p, q, Id()]),
        lambda inner: st.one_of(
            inner.map(operator.invert),
            st.builds(operator.and_, inner, inner),
            st.builds(operator.or_, inner, inner)),
        max_leaves=5)
    return st.builds(
        lambda d, negative: d.negative() if negative else d,
        white_diagrams, st.booleans())


def models():
    from hypothesis import strategies as st
    return st.builds(lambda *v: Model(ar=dict(zip("pqr", v))),
                     *3 * [st.booleans()])


def test_formula_dunders():
    assert ~P == Not(P) and P & Q == And(P)(Q) and P | Q == Or(P)(Q)
    assert P ^ Q == Not(Iff(P)(Q)) and (P <= Q) == Implies(P)(Q)
    assert (P >= Q) == Implies(Q)(P) and Iff(P, Q) == Iff(P)(Q)
    assert (P <= Q <= P) == (Q <= P)  # Python chains, as documented
    assert P < Q and not Q < P and sorted([Q, P]) == [P, Q]
    assert {P & Q: 1}[And(P)(Q)] == 1


def test_formula_printing():
    cases = {
        P & ~Q: ("p & ~q", r"p \wedge \neg q"),
        (P | Q) & P: ("(p | q) & p", r"(p \vee q) \wedge p"),
        P <= (Q <= P): ("p <= (q <= p)", r"p \to q \to p"),
        (P <= Q) <= P: ("(p <= q) <= p", r"(p \to q) \to p"),
        P ^ Q: ("p ^ q", r"\neg (p \leftrightarrow q)"),
        Iff(Top, Bottom): ("Iff(Top, Bottom)", r"\top \leftrightarrow \bot"),
        ~(P & Q): ("~(p & q)", r"\neg (p \wedge q)"),
        Prop(lambda r: r & P): ("Prop(lambda r: r & p)",
                                r"\lambda r.\, r \wedge p")}
    for formula, (string, latex) in cases.items():
        assert str(formula) == string and formula.to_latex() == latex
        assert formula._repr_latex_() == f"${latex}$"
        assert eval(str(formula), Formula.str_environment(formula)) == formula
        assert eval(repr(formula), Formula.environment()) == formula


def test_formula_normal_form():
    term = Prop(lambda r: r & P)(Q)
    assert term.normal_form() == Q & P
    assert term.eval(Model(ar={"p": 1, "q": 1})).array.all()


def test_formula_diagrams():
    assert (P <= Q).to_diagram() == ~(p @ ~q)
    assert (P | Q).to_diagram() == ~(~p @ ~q) and Top.to_diagram() == Id()
    with raises(TypeError):
        Prop(lambda r: r).nested().to_diagram()


def test_formula_agrees_with_its_diagram():
    from hypothesis import given, settings

    @settings(max_examples=100, deadline=None)
    @given(formulas(), models())
    def check(formula, model):
        assert formula.eval(model) == model(formula.to_diagram())
        assert eval(str(formula), Formula.str_environment(formula))\
            == formula
    check()


def test_diagram_agrees_with_its_formula():
    from hypothesis import given, settings

    @settings(max_examples=100, deadline=None)
    @given(diagrams(), models())
    def check(diagram, model):
        formula = diagram.to_formula()
        assert model(formula.to_diagram()) == model(diagram)
        assert formula.eval(model) == model(diagram)
    check()
