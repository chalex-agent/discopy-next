import operator
from itertools import product

from pytest import raises

from discopy.peirce.alpha import black, white
from discopy.peirce.beta import *
from discopy.tensor import Dim
from discopy.utils import AxiomError

x = Ty("x")
R, S = Box("R", x, x), Box("S", x, x)


def test_coloured_wires():
    y = x.ar(Wire("x", dom=black))
    for colour, typ in ((white, x), (black, y)):
        for diagram in (Spider(1, 2, typ), Spider(2, 0, typ), Swap(typ, typ)):
            assert diagram.colour == colour
            assert diagram.negative().colour != colour
    with raises(AxiomError):
        Swap(x, y)
    assert (~R).arg.dom == y and (~R).dom == x


def test_dunders():
    assert R & S == Spider(1, 2, x) >> R @ S >> Spider(2, 1, x)
    assert R | S == ~(~R & ~S)
    assert R.relative_sum(S) == ~(~R >> ~S)
    assert R.par(S) == ~(~R @ ~S)


def test_model():
    for r in product((0, 1), repeat=4):
        M = Model(ob={"x": 2}, ar={"R": r})
        assert M(~~R) == M(R) and M(R.negative()) == M(~R)
        assert (M(~R).array == ~M(R).array).all()
        assert (M(Id(x)) <= M(R)) == M(R).array.diagonal().all()


def test_axioms_hold():
    from random import Random
    random, models = Random(0), []
    for n in (1, 2, 3):
        for _ in range(3):
            models.append(Model(ob={"x": n}, ar={
                name: [random.random() < .5 for _ in range(n * n)]
                for name in "abcd"}))
    assert len(Model.axioms) == 67
    for law in Model.axioms.values():
        for model in models:
            assert law(model=model), (law.name, model)


def test_rotated_cut():
    model = Model(ob={"x": 2}, ar={"R": [[1, 1], [0, 0]]})
    assert model((~R).r) == model(~R).r and model((~R).l) == model(~R).l
    assert (~R).r.up_to() == (~R).up_to().transpose()
    assert Diagram.rotate_contravariance_rigid(f=~R, g=~S)


def test_boundaries():
    from discopy.peirce.alpha import white
    R2, S2 = Box("R2", x @ x, x @ x), Box("S2", x @ x, x @ x)
    model = Model(ob={"x": 2}, ar={"R2": [1, 0] * 8, "S2": [1, 1, 0, 0] * 4})
    r, s = model(R2).array, model(S2).array
    assert (model(R2 & S2).array == (r & s)).all()
    assert (model(R2 | S2).array == (r | s)).all()
    p = Box("p", Ty.id(white), Ty.id(white))
    unit = Model(ar={"p": True})
    assert unit(p & p).array.all() and unit(p | ~p).array.all()
    assert Id().dom == Ty.id(white)


def test_flags():
    assert not R.is_deterministic and not R.is_affine
    assert not (~R).is_deterministic and not (~R).is_affine
    assert Box("f", x, x, is_deterministic=True).is_deterministic


def test_negative_keeps_flags():
    f = Box("f", x, x, is_deterministic=True, is_affine=True)
    assert f.negative().negative() == f and f.negative().is_deterministic


def test_cups_caps_traces():
    model = Model(ob={"x": 2}, ar={"R": [[1, 1], [0, 0]]})
    snake = x @ Diagram.caps(x, x) >> Diagram.cups(x, x) @ x
    assert model(snake) == model(Id(x))
    r = model(R).array.reshape(2, 2)
    assert (model((R @ x).trace()).array.reshape(2, 2) == r).all()


def test_unfuse_keeps_cuts():
    model = Model(ob={"x": 2}, ar={"R": [1, 0, 1, 1]})
    diagram = Spider(3, 2, x) >> ~R @ x
    assert isinstance(diagram.unfuse(), Diagram)
    assert model(diagram.unfuse()) == model(diagram)


def test_model_functor_default():
    model = Model(ob={"x": 2})
    assert model.functor()(Spider(1, 2, x)) == model(Spider(1, 2, x))


def test_permutations_keep_colours():
    model = Model(ob={"x": 2}, ar={"S": [1, 0, 1, 1, 0, 0, 1, 1] + 4 * [0, 1]})
    S = Box("S", x @ x, x @ x)
    swapped = S.permute(1, 0)
    assert swapped.cod == x @ x and swapped == S >> Swap(x, x)
    assert model(swapped) == model(S >> Swap(x, x))
    assert Diagram.from_cospan(x, [0], [0, 0]) == Spider(1, 2, x)
    y = Ty(Wire("y", dom=black, cod=black))
    assert Diagram.permutation([1, 0], [y, y]).cod == y @ y


def test_sums_stay_peirce():
    S = Box("S", x, x)
    model = Model(ob={"x": 2}, ar={"R": [1, 0, 0, 0], "S": [0, 0, 0, 1]})
    assert isinstance(R + S, Sum) and isinstance((R + S).negative(), Sum)
    assert model(R + S) == model(R) + model(S)
    assert model((R + S).negative()) == model(~(R + S))


def test_connectives_in_either_region():
    S = Box("S", x, x)
    for r, s in product(product((0, 1), repeat=4), repeat=2):
        model = Model(ob={"x": 2}, ar={"R": list(r), "S": list(s)})
        for d, e in ((R, S), (R.negative(), S.negative())):
            a, b = (model(f).array.astype(bool).reshape(2, 2) for f in (d, e))
            assert (model(d & e).array.reshape(2, 2) == (a & b)).all()
            assert (model(d | e).array.reshape(2, 2) == (a | b)).all()
            assert (model(d.relative_sum(e)).array.reshape(2, 2)
                    == (a[:, :, None] | b[None]).all(axis=1)).all()
            assert (model(d.par(e)).array.reshape(2, 2, 2, 2)
                    == (a[:, None, :, None] | b[None, :, None, :])).all()


def test_black_spiders_on_any_boundary():
    y = Ty(Wire("y", dom=black, cod=black))
    model = Model(ob={"y": 2})
    assert Diagram.copy(y @ y).cod == y @ y @ y @ y
    assert Diagram.copy(Ty.id(black)).dom == Ty.id(black)
    white_copy = Model(ob={"y": 2})(Diagram.copy(y @ y).negative())
    assert model(Diagram.copy(y @ y)) == white_copy.map(
        lambda v: not v, dtype=bool)


def test_empty_type_is_white():
    b = Box("b", Ty(), Ty())
    assert b.colour == white and (~b).colour == white
    assert (b @ R).colour == white
    model = Model(ar={"b": True})
    assert model(b).array.all() and not model(~b).array.any()


def test_black_connectives_add_no_cuts():
    Rb, Sb = R.negative(), S.negative()
    assert Rb | Sb == Rb.conjunction(Sb) and Rb & Sb == ~(~Rb | ~Sb)


def test_str_reads_back():
    for term in (~R, ~~R, (~R)[::-1], ~(R >> S), R | S):
        assert eval(str(term), type(term).str_environment(term)) == term
    assert str(~R) == "~R" and str((~R)[::-1]) == "~R[::-1]"


def test_cut_of_a_subclass():
    from discopy.utils import category

    @category
    class Gamma(Diagram):
        pass

    y = Gamma.ob("x")
    box = Gamma.Box("R", y, y)
    assert isinstance(~box, Gamma.Cut) and issubclass(Gamma.Cut, Cut)
    assert (~box).negative().arg == box


X = Sort("X")
Rel, Pred, k = (X >> (X >> Prop))("R"), (X >> Prop)("S"), X("k")


def formulas(depth=3, variables=(), order=1):
    """ Closed formulas on R, S and k, quantifying over sorts of order 1
    and, for ``order`` above 1, over predicates of X. """
    from hypothesis import strategies as st
    individuals = [k, *(v for v in variables if v.cod == X)]
    predicates = [Pred, *(v for v in variables if v.cod == X >> Prop)]
    atoms = st.one_of(
        st.builds(lambda f, u: f(u), st.sampled_from(predicates),
                  st.sampled_from(individuals)),
        st.builds(Rel, st.sampled_from(individuals),
                  st.sampled_from(individuals)),
        st.builds(Eq, st.sampled_from(individuals),
                  st.sampled_from(individuals)),
        st.sampled_from([Top, Bottom]))
    if not depth:
        return atoms
    inner = formulas(depth - 1, variables, order)
    sorts = [X] + [X >> Prop] * (order > 1)

    def quantify(name, sort):
        var = Variable(f"v{len(variables)}", sort)
        return formulas(depth - 1, variables + (var, ), order).map(
            lambda body: Formula.logical(name, sort)(Lambda(var, body)))
    return st.one_of(
        atoms, inner.map(operator.invert),
        *(st.builds(f, inner, inner) for f in (
            operator.and_, operator.or_, operator.le, operator.xor)),
        st.sampled_from([(n, s) for n in ("Forall", "Exists")
                         for s in sorts]).flatmap(lambda pair: quantify(*pair)))


def models(sizes=(1, 2)):
    from hypothesis import strategies as st

    def model(n):
        return st.builds(
            lambda r, s, i: Model(ob={"X": n}, ar={
                "R": r, "S": s, "k": [j == i for j in range(n)]}),
            st.lists(st.booleans(), min_size=n * n, max_size=n * n),
            st.lists(st.booleans(), min_size=n, max_size=n),
            st.integers(0, n - 1))
    return st.sampled_from(sizes).flatmap(model)


def relations():
    from hypothesis import strategies as st
    leaves = [R, S, Id(x), black_id(x), Spider(1, 2, x) >> Spider(2, 1, x),
              x @ Diagram.caps(x, x) >> Diagram.cups(x, x) @ x,
              Spider(1, 0, x) >> Spider(0, 1, x),
              R[::-1]]
    return st.recursive(
        st.sampled_from(leaves), lambda inner: st.one_of(
            inner.map(operator.invert), inner.map(lambda d: d[::-1]),
            *(st.builds(f, inner, inner) for f in (
                operator.and_, operator.or_, operator.rshift,
                Diagram.relative_sum))), max_leaves=4)


def test_quantifiers_and_equality():
    u, v = Variable("u", X), Variable("v", X)
    assert Forall(X)(lambda u: Pred(u)) == Forall(X)(X(lambda u: Pred(u)))
    assert X.forall(lambda u: Pred(u)) == Forall(X)(lambda u: Pred(u))
    assert X.exists(lambda u: Pred(u)) == Exists(X)(lambda u: Pred(u))
    assert Forall(X, X)(lambda u, v: Rel(u, v)) == Forall(X)(
        lambda u: Forall(X)(lambda v: Rel(u, v)))
    assert Eq(u, v) == Eq(X)(u)(v) and Eq(X).cod == X >> (X >> Prop)
    assert Rel(u, v) == Rel(u)(v)
    higher = Forall(X >> Prop)(lambda P: Exists(X)(lambda u: P(u)))
    assert higher.cod == Prop and not higher.freevars
    with raises(TypeError):
        Forall(X, X)(lambda u: Pred(u))


def test_formula_printing():
    cases = {
        Forall(X)(lambda u: Rel(u, u) & ~Pred(u)): (
            "X.forall(lambda u: R(u, u) & ~S(u))",
            r"\forall u.\, R(u, u) \wedge \neg S(u)"),
        Exists(X)(lambda y: Pred(y) & Rel(y, k)): (
            "X.exists(lambda y: S(y) & R(y, k))",
            r"\exists y.\, S(y) \wedge R(y, k)"),
        Eq(k, k) <= Pred(k): ("Eq(k, k) <= S(k)", r"k = k \to S(k)"),
        Forall(X >> Prop)(lambda P: P(k)): (
            "(X >> Prop).forall(lambda P: P(k))", r"\forall P.\, P(k)"),
        Exists(X)(Pred): ("X.exists(S)", r"\exists\, S"),
        Eq(X): ("Eq(X)", r"\mathrm{Eq}")}
    for formula, (string, latex) in cases.items():
        assert str(formula) == string and formula.to_latex() == latex
        assert eval(str(formula), Formula.str_environment(formula)) == formula
        assert eval(repr(formula), Formula.environment()) == formula
    mortal, Thetis = (X >> Prop)("mortal"), X("Thetis")
    loves = (X >> (X >> Prop))("loves")
    assert Exists(X)(lambda y: mortal(y) & loves(y, Thetis))._repr_latex_()\
        == r"$\exists y.\, \mathrm{mortal}(y) \wedge "\
        r"\mathrm{loves}(y, \mathrm{Thetis})$"


def test_formula_normal_form():
    every = (X >> Prop)(lambda P: (X >> Prop)(
        lambda Q: Forall(X)(lambda u: P(u) <= Q(u))))
    term = every.nested()(Pred)(X(lambda u: Rel(u, k)).nested())
    assert term.normal_form() == Forall(X)(lambda u: Pred(u) <= Rel(u, k))


def test_formula_to_diagram_splits():
    formula = X(lambda u: X(lambda v: Rel(u, v)))
    assert formula.to_diagram().dom == Ty("X", "X")
    relation = formula.to_diagram(dom=Ty("X"), cod=Ty("X"))
    model = Model(ob={"X": 2}, ar={"R": [1, 1, 0, 1]})
    assert model(relation) == model(Box("R", Ty("X"), Ty("X")))
    with raises(ValueError):
        formula.to_diagram(dom=Ty("Y"))


def test_first_order_agrees_with_its_diagram():
    from hypothesis import given, settings

    @settings(max_examples=60, deadline=None)
    @given(formulas(), models())
    def check(formula, model):
        assert formula.eval(model) == model(formula.to_diagram())
        assert eval(str(formula), Formula.str_environment(formula))\
            == formula
    check()


def test_higher_order_agrees_with_its_diagram():
    from hypothesis import given, settings

    @settings(max_examples=30, deadline=None)
    @given(formulas(depth=2, order=2), models())
    def check(formula, model):
        assert formula.eval(model) == model(formula.to_diagram())
    check()


def test_third_order():
    Quantifier = (X >> Prop) >> Prop
    nonempty = Forall(Quantifier)(lambda Q: Q(Pred) | ~Q(Pred))
    some = Exists(Quantifier)(lambda Q: Forall(X >> Prop)(
        lambda P: Iff(Q(P), Exists(X)(lambda u: P(u)))))
    for n in (1, 2):
        model = Model(ob={"X": n}, ar={"S": [1] * n})
        assert nonempty.eval(model).array.all()
        assert some.eval(model).array.all()
    model = Model(ob={"X": 1}, ar={"S": [1]})
    assert model(some.to_diagram()).array.all()


def test_diagram_agrees_with_its_formula():
    from hypothesis import given, settings, strategies as st

    @settings(max_examples=60, deadline=None)
    @given(relations(), models(), st.booleans())
    def check(diagram, model, negative):
        diagram = diagram.negative() if negative else diagram
        model = Model(ob={"x": model.ob["X"]}, ar=model.ar | {
            "S": model.ar["R"]})
        formula = diagram.to_formula()
        assert model(formula.to_diagram(dom=diagram.dom, cod=diagram.cod))\
            == model(diagram)
    check()


def test_spiders_cups_and_caps_read_back():
    u = Ty("X")
    for diagram in (Spider(2, 3, u), Diagram.cups(u, u), Diagram.caps(u, u),
                    Swap(u, u), Spider(0, 0, u), ~Id(u)):
        formula = diagram.to_formula()
        for n in (1, 2):
            model = Model(ob={"X": n})
            assert model(formula.to_diagram(
                dom=diagram.dom, cod=diagram.cod)) == model(diagram)
            assert formula.eval(model) == model(formula.to_diagram())
    assert str(Diagram.cups(u, u).to_formula())\
        == "X(lambda x0: X(lambda x1: Eq(x0, x1)))"


def test_model_of_formulas():
    assert Model(ob={"Prop": 3}).dim("Prop") == 2
    u, v = Variable("u", X), Variable("v", X)
    model = Model(ob={"X": 2}, ar={"S": [1, 0]})
    tensor = Pred(u).eval(model, context=[v, u])
    assert tensor.dom == Dim(2, 2)
    assert tensor.array.reshape(2, 2).astype(int).tolist() == [[1, 0], [1, 0]]


def test_inferences_on_relations():
    R, S = Box("R", x, x), Box("S", x, x)
    steps = [DoubleCut(R), DoubleCut(R.negative()), DoubleCut(R & ~S),
             Erase(R), Erase(R & S), Insert(R.negative()),
             Iterate(R, S), Iterate(R, ~S, is_dagger=True),
             Iterate(R.negative(), S.negative())]
    assert Erase(R).cod == Spider(1, 0, x) >> Spider(0, 1, x)
    assert Iterate(R, S).cod == R & ~(R & S)
    for n in (1, 2):
        relations = list(product((0, 1), repeat=n * n))[::1 if n < 2 else 3]
        for r, s in product(relations, repeat=2):
            M = Model(ob={"x": n}, ar={"R": r, "S": s})
            for step in steps + [~step for step in steps]:
                assert all((M(layer.dom).array <= M(layer.cod).array).all()
                           for layer in step.inside), step
            for step in steps:
                if not isinstance(step, (Erase, Insert)):
                    assert M(step.dom) == M(step.cod), step


def test_double_cuts_of_formulas():
    X = Sort("X")
    P, Q = (X >> Prop)("P"), (X >> Prop)("Q")
    clean = Forall(X)(lambda v: P(v) <= Q(v)).to_diagram()
    assert clean.double_cut() is None
    twice = Forall(X)(lambda v: ~~(P(v) <= Q(v))).to_diagram()
    proof = twice.eliminate_double_cuts()
    assert type(proof) is Rewrite and proof.cod == clean
    layer, = proof.inside
    assert layer.frame(0) == twice.to_drawing()


def test_extend_is_sound():
    x = Ty("x")
    d, h = Box("D", x, Ty()), Box("H", x, Ty())
    step = Extend(d, h)
    for n in (1, 2, 3):
        for D, H in product(product((0, 1), repeat=n), repeat=2):
            M = Model(ob={"x": n}, ar={"D": list(D), "H": list(H)})
            assert (M(step.dom).array <= M(step.cod).array).all()
    with raises(AxiomError):
        step.dagger()
