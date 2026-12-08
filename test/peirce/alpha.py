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
        Not.to_diagram()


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


def entails(M, rewrite):
    return all((M(layer.dom).array <= M(layer.cod).array).all()
               for layer in rewrite.inside)


white_graphs = [p, q, p @ ~q, ~(p @ q), ~~p, Id(Ty())]
inferences = [DoubleCut(d) for d in white_graphs + [
    d.negative() for d in white_graphs]] + [Erase(d) for d in white_graphs]\
    + [Insert(d.negative()) for d in white_graphs] + [
        Iterate(d, e) for d in white_graphs for e in white_graphs[:4]] + [
        Iterate(d.negative(), e.negative()) for d in white_graphs[:3]
        for e in white_graphs[:3]]


def test_inferences_are_sound():
    for P, Q in product((False, True), repeat=2):
        M = Model(ar={"p": P, "q": Q})
        for step in inferences:
            assert entails(M, step), step
            assert entails(M, ~step), step
            side = p if step.dom.colour == white else p.negative()
            assert entails(M, step.whisker(left=side, right=side)), step
            if step.dom.colour == black:
                assert entails(M, step.bubble()), step
            if not isinstance(step, (Erase, Insert)):
                assert M(step.dom) == M(step.cod), step
                assert entails(M, step.dagger()), step


def test_negative_reverses():
    for step in inferences:
        negative = step.negative()
        assert (negative.dom, negative.cod) == (
            step.cod.negative(), step.dom.negative())
        assert negative.negative() == step
        assert ((~step).dom, (~step).cod) == (~step.cod, ~step.dom)


def test_erase_and_insert_by_region():
    with raises(AxiomError):
        Erase(p.negative())
    with raises(AxiomError):
        Insert(p)
    with raises(AxiomError):
        Erase(p).dagger()
    with raises(AxiomError):
        Insert(p.negative()).dagger()
    assert Erase(p).negative() == Insert(p.negative())
    assert (Erase(q).whisker(left=p).dom, Erase(q).whisker(left=p).cod)\
        == (p @ q, p)


def test_reversible_inferences():
    for step in (DoubleCut(p @ ~q), Iterate(p, ~q)):
        assert step.dagger().dagger() == step
        assert (step >> step.dagger()).cod == step.dom
    assert Iterate(p, q).dom == p @ ~q
    assert Iterate(p, q).cod == p @ ~(p @ q)
    assert DoubleCut(p).dom == ~~p == Cut(Cut(p, dom=Ty.id(black)))


def test_deep_inference():
    step = DoubleCut(q.negative()).whisker(left=p.negative()).bubble()
    layer, = step.inside
    assert layer.steps == (DoubleCut(q.negative()), )
    assert (step.dom, step.cod) == (~(p @ ~~q), ~(p @ q))
    assert layer.frame(0) == step.dom.to_drawing()
    assert layer.frame(1) == step.cod.to_drawing()
    assert len(step.frames(2)) >= 3


def test_eliminate_double_cuts():
    for d in (~~~p, ~(p @ ~~(q @ ~~~~p)), ~~p @ ~~~~q, p @ q):
        proof = d.eliminate_double_cuts()
        assert proof.cod.double_cut() is None
        assert all(isinstance(step, DoubleCut)
                   for layer in proof.inside for step in layer.steps)
        for P, Q in product((False, True), repeat=2):
            M = Model(ar={"p": P, "q": Q})
            assert M(proof.dom) == M(proof.cod)
    assert (~~~p).eliminate_double_cuts().cod == ~p
    assert (~(p @ ~~(q @ ~~~~p))).eliminate_double_cuts().cod\
        == ~(p @ q @ p)


def test_modus_ponens_gif():
    proof = Iterate(p, ~q, is_dagger=True)\
        >> DoubleCut(q).whisker(left=p) >> Erase(p).whisker(right=q)
    assert (proof.dom, proof.cod) == (p @ ~(p @ ~q), q)
    frames = proof.frames(2)
    assert frames[0] == proof.dom.to_drawing()
    assert frames[-1] == proof.cod.to_drawing()


def test_formula_has_no_double_cut():
    from discopy.peirce.formula import Prop, Not
    P, Q = Prop("p"), Prop("q")
    for formula in (P <= Q, Not(P) | Q, Not(P) <= Not(Q), (P <= Q) | P):
        diagram = formula.to_diagram()
        assert diagram.double_cut() is None, formula
        for a, b in product((False, True), repeat=2):
            M = Model(ar={"p": a, "q": b})
            assert formula.eval(M) == M(diagram)


def test_double_cut_inside_a_named_cut():
    named = Cut((p @ ~~q).negative(), name="c")
    proof = named.eliminate_double_cuts()
    assert len(proof.inside) == 1
    assert proof.cod == Cut((p @ q).negative(), name="c")
