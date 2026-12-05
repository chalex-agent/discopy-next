from hypothesis import HealthCheck, assume, given, settings
from hypothesis import strategies as st
from pytest import mark, raises

from discopy import compact, frobenius, hypergraph
from discopy.feedback import symmetric as feedback
from discopy.interaction import (
    Agent, Compact, Configuration, Functor, Id, Int, Interaction, Name, Net,
    Pair, Rewriter, Ribbon, Semicompact, System, Term, Ty, combinators)
from discopy.monoidal import Interchange
from discopy.symmetric import Slide
from discopy.monoidal import List
from discopy.utils import AxiomError


def test_Ty_repr():
    t = Ty[int](positive=1, negative=2)
    assert repr(t)\
        == str(t) == "interaction.Ty[int](positive=1, negative=2)"


def test_Ty_str():
    X, Y, Z, W = map(Ty, "XYZW")
    assert str(X @ -Y @ Z @ -W) == "X @ Z @ -Y @ -W"


def test_Ty_unit():
    assert Ty.unit() == Ty()
    assert Ty[int].unit() == Ty[int]() == Ty[int](0, 0)
    assert Ty[tuple].unit() == Ty[tuple]((), ())


def test_Ty_negatives():
    assert Ty.negatives is reversed
    x, y = Ty[List[int]]((1, ), (2, )), Ty[List[int]]((3, ), (4, ))
    assert x @ y == Ty[List[int]]((1, 3), (4, 2))
    with raises(TypeError):
        x @ Ty[int](1, 2)


def test_Diagram_permutation():
    from discopy import compact
    x0, x1, y0, y1, z0, z1 = map(
        compact.Ty, ("x0", "x1", "y0", "y1", "z0", "z1"))
    x, y, z = (
        Ty[compact.Ty](x0, x1),
        Ty[compact.Ty](y0, y1),
        Ty[compact.Ty](z0, z1))
    diagram = Int(compact.Diagram)
    permutation = diagram.permutation([2, 0, 1], [x, y, z])
    assert permutation.dom == x @ y @ z
    assert permutation.cod == z @ x @ y
    assert diagram.permutation([0, 1, 2], [x, y, z])\
        == diagram.id(x @ y @ z)
    with raises(ValueError):
        diagram.permutation([1, 0], [x, y, z])


def test_snake_equations():
    from discopy.feedback import symmetric
    x = Ty[symmetric.Ty](symmetric.Ty("A"), symmetric.Ty("B"))
    D = Int(symmetric.Diagram)
    hypergraph = lambda diagram: diagram.inside.to_hypergraph()
    left_snake = D.caps(x, -x) @ D.id(x) >> D.id(x) @ D.cups(-x, x)
    right_snake = D.id(x) @ D.caps(-x, x) >> D.cups(x, -x) @ D.id(x)
    assert hypergraph(left_snake) == hypergraph(D.id(x))
    assert hypergraph(right_snake) == hypergraph(D.id(x))


def test_ValueError():
    from discopy.ribbon import Ty as T, Diagram as D, Box as B
    x, y, z = map(Ty[T], "xyz")
    f = B("f", T("x"), T("y"))
    with raises(ValueError):
        Int(D)(f, x, z)
    with raises(ValueError):
        Int(D)(f, z, y)


def test_IndexError():
    with raises(IndexError):
        return Id()[:]


def test_Ty_split():
    from discopy import lens
    from discopy.symmetric import Ty as T
    x, x_, y, y_ = map(T, ["x", "x'", "y", "y'"])
    X, Y = Ty[T](x, x_), Ty[T](y, y_)
    assert (X @ Y).split() == (X, Y) == (X @ Y).split(left=True)
    assert (X @ Y).split(0) == (X @ Y, Ty[T]())
    assert (X @ Y).split(0, left=True) == (Ty[T](), X @ Y)
    assert (X @ Y).split((2, 1)) == (Ty[T](T(), x_), Ty[T](x @ y, y_))
    assert (X @ Y).split((1, 0), left=True) == (Ty[T](x), Ty[T](y, y_ @ x_))
    X, Y = lens.Ty(x, x_), lens.Ty(y, y_)
    assert (X @ Y).split() == (X, Y) == (X @ Y).split(left=True)
    assert not Ty[T]() and X and -X
    with raises(ValueError):
        (X @ Y).split(3)
    with raises(ValueError):
        (X @ Y).split((0, -1))


def test_trace():
    from discopy.feedback import symmetric
    from discopy.feedback.symmetric import Ty as T, Box
    a, a_, u, u_, b, b_ = map(T, ["a", "a'", "u", "u'", "b", "b'"])
    A, U, B = Ty[T](a, a_), Ty[T](u, u_), Ty[T](b, b_)
    D = Int(symmetric.Diagram)
    hypergraph = lambda diagram: diagram.inside.to_hypergraph()
    f = D(Box("f", a @ u @ u_ @ b_, b @ u @ u_ @ a_), A @ U, B @ U)
    feedback = A @ D.caps(U, -U) >> f @ -U >> B @ D.cups(U, -U)
    assert f.trace().dom == A and f.trace().cod == B
    assert hypergraph(f.trace()) == hypergraph(feedback)
    assert hypergraph(f.trace((1, 0)).trace((0, 1))) == hypergraph(f.trace())\
        == hypergraph(f.trace((0, 1)).trace((1, 0)))
    U_, A_, B_ = Ty[T](u), Ty[T](a, u_ @ a_), Ty[T](b, u_ @ b_)
    feedback = A_ @ D.caps(U_, -U_) >> f @ -U_ >> B_ @ D.cups(U_, -U_)
    assert hypergraph(f.trace((1, 0))) == hypergraph(feedback)
    g = D(Box("g", u @ a @ b_ @ u_, u @ b @ a_ @ u_), U @ A, U @ B)
    feedback = D.caps(-U, U) @ A >> -U @ g >> D.cups(-U, U) @ B
    assert hypergraph(g.trace(left=True)) == hypergraph(feedback)
    assert f.trace(0) == f and f.trace((0, 0), left=True) == f
    assert hypergraph(D.braid(U, U).trace()) == hypergraph(D.id(U))
    assert hypergraph(f.r.r) == hypergraph(f) == hypergraph(f.l.l)
    assert hypergraph(f.l) == hypergraph(f.r) == hypergraph(f.transpose())
    assert issubclass(D, Compact) and not hasattr(Ribbon, "swap")
    with raises(AxiomError):
        f.trace(left=True)
    with raises(ValueError):
        f.trace(3)


def test_trace_Matrix():
    import numpy as np
    from discopy.abc import Nat
    from discopy.matrix import Matrix
    D, T = Compact[Matrix[bool]], Ty[Nat]
    rng = np.random.default_rng(0)

    def diagram(dom, cod):
        shape = (len(dom.positive) + len(cod.negative),
                 len(cod.positive) + len(dom.negative))
        return D(Matrix[bool](rng.integers(0, 2, shape), *shape), dom, cod)

    A, U, B = T(Nat(1), Nat(2)), T(Nat(2), Nat(1)), T(Nat(2), Nat(1))
    f, g, n = diagram(A @ U, B @ U), diagram(U @ A, U @ B), (2, 1)
    assert f.trace(n) == A @ D.caps(U, -U) >> f @ -U >> B @ D.cups(U, -U)
    assert g.trace(n, left=True)\
        == D.caps(-U, U) @ A >> -U @ g >> D.cups(-U, U) @ B
    assert f.trace(n) == f.trace((0, 1)).trace((2, 0))\
        == f.trace((2, 0)).trace((0, 1))
    two = T(Nat(2), Nat(2))
    assert D.braid(two, two).trace(2) == D.id(two)\
        == D.braid(two, two).trace(2, left=True) == D.twist(two)
    h = diagram(A, B)
    assert h.r == h.transpose() and h.r.r == h == h.l.l
    assert h.conjugate() == h.r.dagger()
    assert h.curry().uncurry() == h == h.curry(left=False).uncurry(left=False)


def test_twist():
    from discopy.ribbon import Ty as T
    x = Ty(T("x"), T("u"))
    assert Ribbon.twist(x) == Ribbon.braid(x, x).trace()
    assert Ribbon.twist(x).dom == x == Ribbon.twist(x).cod
    assert Ribbon.twist(x).inside.dom == T("x", "u")


def test_curry():
    from discopy.feedback import symmetric
    from discopy.feedback.symmetric import Ty as T, Box
    x, x_, y, y_, z, z_ = map(T, ["x", "x'", "y", "y'", "z", "z'"])
    X, Y, Z = Ty[T](x, x_), Ty[T](y, y_), Ty[T](z, z_)
    D = Int(symmetric.Diagram)
    hypergraph = lambda diagram: diagram.inside.to_hypergraph()
    f = D(Box("f", x @ y @ z_, z @ y_ @ x_), X @ Y, Z)
    assert f.curry().dom == X and f.curry().cod == Z @ -Y
    assert f.curry(left=False).dom == Y and f.curry(left=False).cod == -X @ Z
    assert f.curry(0) == f == f.uncurry(0)
    for left in (True, False):
        assert hypergraph(f.curry(left=left).uncurry(left=left))\
            == hypergraph(f)
    assert hypergraph(f.curry((2, 0)).uncurry((2, 0))) == hypergraph(f)


def test_Function():
    from discopy import python
    from discopy.python import Function
    D, R = Int(Function), Ty[python.Ty]((float, ), (float, ))
    assert not hasattr(Function, "dagger")
    assert Function.twist(python.Ty(float))(1.) == 1.
    square = D(Function(
        lambda a, da: (a * a, 2 * a * da), (float, float), (float, float)),
        R, R)
    assert D.id(R).inside(1., 2.) == (1., 2.)
    assert (square @ square).inside(2., 3., 10., 100.) == (4., 9., 60., 400.)
    assert D.braid(R, R).inside(1., 2., 3., 4.) == (2., 1., 4., 3.)
    composite = square >> square >> D.id(R)
    assert composite.dom == R == composite.cod
    assert composite.inside.dom == R.positive @ R.negative\
        == composite.inside.cod
    assert composite.inside(2., 1.) == (16., 32.)


def test_additive_Function():
    """ Composition is the token machine of the geometry of interaction. """
    from discopy.python import additive
    X = additive.Function.ob(int)
    D, T = Int(additive.Function), Ty[additive.Function.ob]
    step = lambda forward: D(additive.Function(
        lambda m, n=0: (forward(m), 0) if n == 0 else (m, 1), X @ X, X @ X),
        T(X, X), T(X, X))
    f, g = step(lambda m: m + 1), step(lambda m: 2 * m)
    tokens = lambda diagram: [diagram.inside(5, i) for i in range(2)]
    assert tokens(f >> g) == [(12, 0), (5, 1)]
    assert tokens(D.id(T(X, X)) >> f) == tokens(f)\
        == tokens(f >> D.id(T(X, X)))


def test_Ty_pregroup():
    """ The negation of an integer type is both its adjoints, and it checks
    its cups and caps as a rigid type does. """
    from discopy.abc import Pregroup
    X, Y = map(Ty, "XY")
    assert isinstance(X, Pregroup) and X.l == X.r == -X
    assert X.is_adjoint(-X) and not X.is_adjoint(Y)
    assert (X << Y, X >> Y) == (X @ -Y, -X @ Y)
    X.assert_isadjoint(-X)
    with raises(AxiomError):
        X.assert_isadjoint(Y)
    with raises(AxiomError):
        Ribbon.cups(X, Y)
    with raises(TypeError):
        1 @ X


def test_trace_takes_the_keyword_form():
    from discopy.feedback import symmetric
    from discopy.feedback.symmetric import Ty as T, Box
    a, a_, u, u_, b, b_ = map(T, ["a", "a'", "u", "u'", "b", "b'"])
    A, U, B = Ty[T](a, a_), Ty[T](u, u_), Ty[T](b, b_)
    D = Int(symmetric.Diagram)
    f = D(Box("f", a @ u @ u_ @ b_, b @ u @ u_ @ a_), A @ U, B @ U)
    g = D(Box("g", u @ a @ b_ @ u_, u @ b @ a_ @ u_), U @ A, U @ B)
    assert f.trace() == f.trace(mem=U) == f.trace(cod=B)\
        == f.trace(dom=A, cod=B, mem=U) == f.feedback() == f.feedback(mem=U)
    assert f.trace((1, 0)) == f.trace(mem=Ty[T](u)) == f.feedback((1, 0))
    assert g.trace(left=True) == g.trace(mem=U, left=True)
    assert f.split_memory() == f.split_memory(mem=U) == (A, B, U)
    with raises(TypeError):
        f.trace(1, mem=U)
    with raises(AxiomError):
        f.trace(mem=A)
    with raises(AxiomError):
        f.trace(dom=B, mem=U)


def test_yanking():
    from discopy import compact
    from discopy.abc import Nat
    from discopy.matrix import Matrix
    x = Ty[Nat](Nat(1), Nat(2))
    X = Ty[compact.Ty](compact.Ty("X"), compact.Ty("x'", "y'"))
    assert Compact[Matrix[bool]].yanking(x)
    assert Int(compact.Diagram).yanking.modulo(
        lambda diagram: diagram.inside.to_hypergraph())(X)


def compact_terms():
    from discopy import compact
    T, D = Ty[compact.Ty], Int(compact.Diagram)
    x, y = T(compact.Ty("X"), compact.Ty("x'")), T(compact.Ty("Y"))
    f, g = (D(compact.Box(name, compact.Ty("X"), compact.Ty("Y", "x'")), x, y)
            for name in "fg")
    return x, y, f, g, (x, x @ -y, Ty(), f, f @ g, D.caps(x, -x))


def test_tree():
    from discopy.abc import Nat
    from discopy.matrix import Matrix
    from discopy.utils import dumps, loads
    two = Ty[Nat](Nat(2), Nat(2))
    for term in compact_terms()[-1] + (
            two, Compact[Matrix[bool]].id(two), Ty[int](1, 2),
            Ty[tuple]((1, ), ())):
        loaded = loads(dumps(term))
        assert type(loaded) is type(term) and loaded == term


def test_hash():
    x, y, f, g, terms = compact_terms()
    for term in terms:
        assert hash(term) == hash(type(term)(*vars(term).values()))
    assert len({f, type(f)(f.inside, x, y), g}) == 2


def test_Ty_is_atomic_on_integers():
    assert Ty[int](1, 1).is_atomic
    assert not Ty[int](1, 2).is_atomic and not Ty[int]().is_atomic


def test_Functor_into_Int_takes_its_dagger():
    """ rel-int/discopy-next#373: an integer diagram declares a dagger
    category, so a daggered box maps to the dagger of its image. """
    from discopy import compact, monoidal
    from discopy.abc import DaggerCategory
    assert issubclass(Ribbon, DaggerCategory)
    X, U = map(compact.Ty, "XU")
    T = Ty[compact.Ty](X, U)
    image = Int(compact.Diagram)(
        compact.Box("f", X @ U @ U, X @ X @ U), T, T @ T)
    f = monoidal.Box("f", monoidal.Ty("X"), monoidal.Ty("X", "X"))
    F = monoidal.Functor(
        {monoidal.Ty("X"): T}, {f: image}, cod=Int(compact.Diagram))
    assert F(f.dagger()) == image.dagger()


def test_Functor_into_Int_with_no_dagger_reads_ar_map():
    """ rel-int/discopy-next#631: integer diagrams over python functions
    have no dagger, so a daggered box is read off ar_map. """
    from discopy import monoidal, python
    D = Int(python.Function)
    assert not D.has_dagger()
    R = Ty[python.Function.ob]((float, ), (float, ))
    square = D(python.Function(
        lambda a, da: (a * a, 2 * a * da), (float, float), (float, float)),
        R, R)
    X = monoidal.Ty("X")
    f = monoidal.Box("f", X, X)
    shift = D(python.Function(
        lambda a, da: (a + 1, da), (float, float), (float, float)), R, R)
    F = monoidal.Functor({X: R}, {f: square, f.dagger(): shift}, cod=D)
    assert F(f).inside(2., 1.) == (4., 4.)
    assert F(f.dagger()).inside(2., 1.) == (3., 1.)


def test_Int_dispatches_on_the_level():
    from discopy import balanced, compact, ribbon, symmetric
    from discopy.abc import CompactCategory
    assert Int(ribbon.Diagram) is Ribbon
    assert Int(compact.Diagram) is Compact[compact.Diagram]
    assert issubclass(Int(compact.Diagram), CompactCategory)
    assert not issubclass(Int(ribbon.Diagram), CompactCategory)
    for category in (symmetric.Diagram, balanced.Diagram, compact.Ty, 42):
        with raises(TypeError, match="not a balanced traced category"):
            Int(category)


def test_combinators_labelled_duplicators():
    system: System = combinators
    A = compact.Ty("A")
    agents = [Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)] + [
        Agent("δ", A @ A, A, data=label) for label in (0, 1)]
    for alpha in agents:
        for beta in agents:
            rule = system(alpha, beta)
            assert (rule.dom, rule.cod) == (alpha.dom, beta.dom)
    d0, d1 = agents[2:]
    assert system(d0, d0) == Net.id(A @ A) != system(d0, d1)
    assert set(system(d0, d1).boxes) >= {d0, d1[::-1]}


def to_frobenius(graph):
    """ A net as a frobenius hypergraph, each agent principal port first. """
    X, boxes, box_wires = frobenius.Ty("X"), [], []
    for box, (dom, cod) in zip(graph.boxes, graph.box_wires):
        principal, aux = (dom, cod) if box.is_dagger else (cod, dom)
        boxes.append(frobenius.Box(box.name, X, X ** len(aux), data=box.data))
        box_wires.append((principal, aux))
    return frobenius.Hypergraph(
        X ** len(graph.dom), X ** len(graph.cod), tuple(boxes),
        (graph.dom_wires, tuple(box_wires), graph.cod_wires),
        (X, ) * graph.n_spiders)


@st.composite
def nets(draw, typ, labels):
    """
    Random combinator nets on ``typ``, each agent upright or upside down,
    their ports wired at random: any two on a self-dual wire, an output to
    an input otherwise, with free ports to even them out and a loop or not.
    """
    self_dual = typ.r == typ
    cells = draw(st.lists(st.tuples(
        st.sampled_from("γδε"), st.sampled_from(labels), st.booleans()),
        max_size=10))
    boxes, ends = [], []
    for j, (name, label, dagger) in enumerate(cells):
        agent = Agent(name, typ ** (0 if name == "ε" else 2), typ,
                      data=label if name == "δ" else None)
        boxes.append(agent[::-1] if dagger else agent)
        ends.append(((j, int(not dagger), 0), not dagger))
        ends += [((j, int(dagger), i), dagger) for i in range(len(agent.dom))]
    extra = draw(st.integers(0, 2))
    outputs = [end for end, out in ends if out or self_dual]
    inputs = [end for end, out in ends if not out and not self_dual]
    n_dom = 0 if self_dual else extra + max(0, len(inputs) - len(outputs))
    n_cod = 2 * extra + len(outputs) % 2 if self_dual\
        else extra + max(0, len(outputs) - len(inputs))
    outputs += [("dom", i) for i in range(n_dom)]
    inputs += [("cod", i) for i in range(n_cod)]
    if self_dual:
        ends = draw(st.permutations(outputs + inputs))
        wires = list(zip(ends[::2], ends[1::2]))
    else:
        wires = list(zip(outputs, draw(st.permutations(inputs))))
    dom, cod = [0] * n_dom, [0] * n_cod
    box_wires = [[[0] * len(b.dom), [0] * len(b.cod)] for b in boxes]
    for spider, wire in enumerate(wires):
        for end in wire:
            if end[0] in ("dom", "cod"):
                (dom if end[0] == "dom" else cod)[end[1]] = spider
            else:
                box_wires[end[0]][end[1]][end[2]] = spider
    return hypergraph.Hypergraph[Net](
        typ ** n_dom, typ ** n_cod, tuple(boxes), (tuple(dom), tuple(
            (tuple(d), tuple(c)) for d, c in box_wires), tuple(cod)),
        (typ, ) * (len(wires) + draw(st.integers(0, 1))))


@mark.parametrize("typ, labels", [
    (compact.Ty(frobenius.Wire("x")), (None, )),
    (compact.Ty("A"), (None, )),
    (compact.Ty(frobenius.Wire("x")), (0, 1))])
@settings(max_examples=50, deadline=None,
          suppress_health_check=[HealthCheck.too_slow])
@given(data=st.data())
def test_reduce_is_double_pushout(typ, labels, data):
    """
    Reducing a net in place gives the normal form of double-pushout
    rewriting of its frobenius hypergraph, where a wire is self-dual.
    """
    graph = data.draw(nets(typ, labels))
    rewriter = Rewriter(graph)
    try:
        rewriter.interact(combinators, max_steps=30)
    except RuntimeError:
        assume(False)
    agents = [Agent("γ", typ @ typ, typ), Agent("ε", compact.Ty(), typ)] + [
        Agent("δ", typ @ typ, typ, data=label) for label in labels]
    rules = [(to_frobenius((a >> b[::-1]).to_hypergraph()),
              to_frobenius(combinators(a, b).to_hypergraph()))
             for a in agents for b in agents]
    expected = to_frobenius(graph).normal_form(*rules)
    assert to_frobenius(rewriter.to_hypergraph()) == expected
    assert to_frobenius(graph.to_diagram().reduce(combinators)
                        .to_hypergraph()) == expected


def test_reduce_follows_new_active_pairs():
    """
    A net, shrunk by Hypothesis, where a step makes an active pair of two
    agents on a spider already passed, so that reducing it leaves none.
    """
    A = compact.Ty("A")
    gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
    graph = hypergraph.Hypergraph[Net](
        A, compact.Ty(),
        (gamma[::-1], gamma, gamma, gamma, gamma[::-1], gamma, epsilon),
        ((0, ), (((1, ), (2, 3)), ((3, 4), (4, )), ((5, 6), (5, )),
                 ((7, 8), (6, )), ((2, ), (7, 8)), ((9, 0), (1, )),
                 ((), (9, ))), ()), (A, ) * 10)
    rewriter = Rewriter(graph)
    rewriter.interact(combinators)
    assert not any(map(rewriter.active, range(len(rewriter.spider_types))))


A = compact.Ty("A")
gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
delta_0, delta_1 = (Agent("δ", A @ A, A, data=label) for label in (0, 1))
AGENTS = gamma, epsilon, delta_0, delta_1
RULES = [((alpha >> beta.dagger()).to_hypergraph(),
          combinators(alpha, beta).to_hypergraph())
         for alpha in AGENTS for beta in AGENTS]
NETS = [
    gamma, gamma.r, gamma.dagger().l, Net.swap(A, A.r),
    Net.caps(A, A.r) >> Net.cups(A, A.r),
    epsilon @ epsilon >> gamma >> delta_0.dagger(),
    gamma >> delta_0.dagger() >> gamma >> gamma.dagger(),
    epsilon >> delta_1.dagger() >> A @ epsilon.dagger(),
    Net.caps(A.r, A) >> A.r @ delta_0.dagger() >> Net.cups(A.r, A) @ A,
    Net.caps(A.r, A) >> A.r @ (gamma.dagger() >> A @ delta_1.dagger())
    >> Net.cups(A.r, A) @ A @ A >> gamma.dagger() @ A]


def test_Configuration_from_net_to_net():
    from discopy import interaction, pivotal  # noqa: F401  # for eval
    for net in NETS:
        config = Configuration.from_net(net)
        assert config.to_net().to_hypergraph() == net.to_hypergraph()
        assert Configuration.from_net(config.to_net()) == config
        assert eval(repr(config)) == config


def test_Configuration_cycle():
    x, y = Name("x", A), Name("y", A)
    cycle = Configuration((Name("y", A.r), ), ((
        Name("x", A.r), Term(gamma, Term(delta_0, x, y), Term(epsilon))), ))
    assert str(cycle) == "⟨y | x = γ(δ(x, y), ε)⟩"
    assert cycle.indirect(0) is None
    assert Configuration.from_net(cycle.to_net()).to_net().to_hypergraph()\
        == cycle.to_net().to_hypergraph()


def test_Configuration_steps_are_net_rewrites():
    graphs = [net.to_hypergraph() for net in NETS]
    graphs = [g for g in graphs if g.is_monogamous and g.is_acyclic]
    assert len(graphs) == 5
    for graph in graphs:
        config = Configuration.from_net(graph.to_diagram())
        rewrites = list(graph.rewrite(*RULES))
        steps = [config.interact(i, combinators)
                 for i in range(len(config.equations))]
        assert len(rewrites) == len(list(filter(None, steps)))
        for step in filter(None, steps):
            assert step.to_net().to_hypergraph() in rewrites
            for i in range(len(step.equations)):
                if step.indirect(i) is not None:
                    assert step.indirect(i).to_net().to_hypergraph()\
                        == step.to_net().to_hypergraph()
        assert config.normal_form(combinators).to_net().to_hypergraph()\
            == graph.normal_form(*RULES)


def test_Configuration_ValueError():
    with raises(ValueError):
        Name("x", A @ A)
    with raises(ValueError):
        Term(gamma.r, Name("x", A))
    with raises(ValueError):
        Configuration((), ((Term(epsilon), Term(epsilon)), ))


def test_reduction_is_strict_and_agrees_with_hypergraphs():
    A = compact.Ty("A")
    gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
    d0, d1 = (Agent("δ", A @ A, A, data=label) for label in (0, 1))
    agents = gamma, epsilon, d0, d1
    rules = [((a >> b[::-1]).to_hypergraph(),
              combinators(a, b).to_hypergraph())
             for a in agents for b in agents]
    nets = [
        epsilon >> epsilon[::-1],
        gamma >> d0[::-1],
        epsilon @ epsilon >> gamma >> d0[::-1],
        gamma @ d0 >> Net.swap(A, A) >> d1[::-1] @ gamma[::-1],
        d0 @ gamma @ A >> Net.permutation([2, 0, 1], A @ A @ A)
        >> A @ d1[::-1] @ d0[::-1]]
    for net in nets:
        reduction = net.reduction(combinators)
        steps = [step for layer in reduction.inside for step in layer.steps]
        assert reduction.dom == net
        assert all(isinstance(step, (Interchange, Slide, Interaction))
                   for step in steps)
        assert any(isinstance(step, Interaction) for step in steps)
        assert reduction.cod.to_hypergraph()\
            == net.to_hypergraph().normal_form(*rules)\
            == net.reduce(combinators).to_hypergraph()
        assert not reduction.cod.reduction(combinators).inside
        for step in steps:
            assert step.dagger().rebuild() == step.dagger()


@st.composite
def layered_nets(draw):
    """
    Nets of upright agents, a permutation and upside-down agents below,
    whose active pairs all meet through permutations, as the strict
    :meth:`Net.reduction` needs, see #898.
    """
    A = compact.Ty("A")

    def agents():
        return st.lists(st.sampled_from(
            [Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)] + [
                Agent("δ", A @ A, A, data=label) for label in (0, 1)]),
            max_size=3)
    top, bottom = draw(agents()), draw(agents())
    n = max(len(top), len(bottom))
    upper = Net.id().tensor(*top) @ A ** (n - len(top))
    lower = Net.id().tensor(*(a[::-1] for a in bottom))\
        @ A ** (n - len(bottom))
    return upper >> Net.permutation(
        draw(st.permutations(range(n))), A ** n) >> lower


@settings(max_examples=15, deadline=None)
@given(layered_nets())
def test_reduce_is_the_normal_form_of_reduction(net):
    """
    Reducing a net in place gives the codomain of its strict reduction,
    up to hypergraphs, when the strict reduction reaches a normal form.
    """
    reduction = net.reduction(combinators).cod.to_hypergraph()
    rewriter = Rewriter(reduction)
    assume(all(rewriter.redex(combinators, spider) is None
               for spider in range(reduction.n_spiders)))
    assert net.reduce(combinators).to_hypergraph() == reduction


def test_Interaction_at_needs_an_active_pair():
    A = compact.Ty("A")
    gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
    with raises(AxiomError):  # the principal port meets an auxiliary one
        Interaction.at(gamma @ A >> delta, 0, combinators)
    with raises(AxiomError):  # the principal port is the codomain
        Interaction.at(gamma, 0, combinators)
    with raises(AxiomError):  # upside down
        Interaction.at(delta[::-1], 0, combinators)
    with raises(ValueError):  # a rule of the wrong boundaries
        (gamma >> delta[::-1]).reduction(lambda a, b: Net.id(A))

    def failing(alpha, beta):
        raise AxiomError(f"{alpha} and {beta}")
    with raises(ValueError):  # a rule that raises, not a missing pair
        (gamma >> delta[::-1]).reduction(failing)
    epsilon = Agent("ε", compact.Ty(), A)
    foliated = (epsilon @ epsilon >> gamma >> delta[::-1]).foliation()
    with raises(AxiomError):  # a layer of two boxes, not a normal form
        foliated.reduction(combinators)


def test_reduce_an_active_pair_of_dual_types():
    """
    An agent on ``A`` and a rotated one on ``A.r`` make an active pair, which
    the hypergraph keeps as two upright agents on a cup.
    """
    A = compact.Ty("A")
    gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
    gamma_r, delta_r = (Agent(a.name, A.r @ A.r, A.r) for a in (gamma, delta))
    agents = gamma, delta, gamma_r, delta_r
    rules = [(to_frobenius((a >> b.r[::-1].dagger()).to_hypergraph()),
              to_frobenius(combinators(a, b.r[::-1]).to_hypergraph()))
             for a in agents for b in agents if a.cod == b.cod.r]
    for net in (gamma_r >> delta.r, gamma >> delta_r.r,
                gamma_r >> gamma.r):
        expected = to_frobenius(net.to_hypergraph()).normal_form(*rules)
        assert to_frobenius(net.reduce(combinators).to_hypergraph())\
            == expected != to_frobenius(net.to_hypergraph())


def test_Int_acts_on_functors():
    from discopy import ribbon, symmetric
    from discopy.compact import Ty as T, Box, Diagram as D, Functor as F
    from discopy.python import Function
    x, y, z = map(T, "xyz")
    f, g = Box("f", x @ x, y @ y), Box("g", y @ y, z @ x)
    G = F({x: x @ y, y: x, z: y}, {
        f: D.swap(x @ y, x @ y) >> Box("h", x @ y @ x @ y, x @ x),
        g: Box("k", x @ x, y @ y @ x) >> D.swap(y, y @ x)}, cod=D)
    flip = F({x: y, y: x, z: z}, {}, cod=D)
    H = F(flip.ob_map, lambda box: Box(
        box.name + "'", flip(box.dom), flip(box.cod)), cod=D)
    X, Y, Z = Ty[T](x, y), Ty[T](y, x), Ty[T](z, y)
    f_, g_ = Int(D)(f, X, Y), Int(D)(g, Y, Z)
    hypergraph = lambda diagram: (
        diagram.dom, diagram.cod, diagram.inside.to_hypergraph())
    assert hypergraph(Int(G)(f_ >> g_))\
        == hypergraph(Int(G)(f_) >> Int(G)(g_))
    assert hypergraph(Int(G)(f_ @ g_))\
        == hypergraph(Int(G)(f_) @ Int(G)(g_))
    assert Int(G)(X) == Ty[T](x @ y, x) and Int(G)(-X) == -Int(G)(X)
    assert Int(G) >> Int(H) == Int(G >> H) == Int(G).then(other=Int(H))
    assert Int(G).ob_map[X] == Int(G)(X) and Int(G).ar_map[f_] == Int(G)(f_)
    assert (Int(G) >> Int(H))(f_) == Int(H)(Int(G)(f_))
    assert Functor.id(Int(D))(f_) == f_
    R, S = ribbon.Ty("R"), ribbon.Ty("S")
    b = ribbon.Box("b", R @ R, S @ S)
    J = ribbon.Functor({R: S, S: R}, {b: ribbon.Box("c", S @ S, R @ R)},
                       cod=ribbon.Diagram)
    r = Int(ribbon.Diagram)(b, Ty(R, S), Ty(S, R))
    assert Int(J)(r >> r.dagger()) == Int(J)(r) >> Int(J)(r.dagger())
    K = F.below(Function)({x: int, y: int, z: int},
          {f: Function(lambda a, b: (b, a + b), (int, int), (int, int)),
           g: Function(lambda a, b: (a * b, a), (int, int), (int, int))},
          dom=D, cod=Function)
    assert Int(K)(f_ >> g_).inside(2, 3)\
        == (Int(K)(f_) >> Int(K)(g_)).inside(2, 3)
    with raises(TypeError, match="not a balanced traced category"):
        Int(symmetric.Functor({}, {}, cod=D))
    for other in (f, Ty[ribbon.Ty](R), r):
        with raises(TypeError):
            Int(G)(other)


def semicompact_legs(names, dom, cod):
    T, Box = feedback.Ty, feedback.Box
    (x, x_), (y, y_), (r, m) = dom, cod, map(T, names[1:])
    return Semicompact(
        dom, cod, Box(names[0], x @ m.delay(), y @ r),
        Box(names[0] + "'", r @ y_, x_ @ m), r, m)


def test_Semicompact_is_a_category_up_to_swaps():
    T = feedback.Ty
    X, Y, Z, W = (Pair[T](T(x), T(x + "'")) for x in "xyzw")
    f, g, h = (semicompact_legs(names, dom, cod) for names, dom, cod in [
        ("frm", X, Y), ("gsn", Y, Z), ("hto", Z, W)])
    left, right = (f >> g) >> h, f >> (g >> h)
    assert (left.residual, left.memory) == (right.residual, right.memory)
    for term in (right, Semicompact.id(X) >> left, left >> Semicompact.id(W)):
        assert Semicompact.Equation(left, term)
    assert not Semicompact.Equation(
        f >> g, semicompact_legs("krm", X, Y) >> g)
    with raises(AxiomError):
        g >> f


def test_Semicompact_cap_slides_as_feedback_does():
    D, T, S = feedback.Diagram, feedback.Ty, Semicompact
    x, y = T("x"), T("y")
    g, unit = feedback.Box("g", x, y), T()
    left = S.cap(y) >> S.id(S.ob(y.delay())) @ S.negative(g)
    right = S.cap(x) >> S.id(S.ob(unit, x)) @ S.positive(g.delay())
    assert left.dom == right.dom and left.cod == right.cod
    swap, boundary = D.swap(x, y.delay()), dict(dom=x, cod=y.delay())
    assert feedback.Equation(
        left.comb(), (swap >> y.delay() @ g).feedback(mem=y, **boundary))
    assert feedback.Equation(
        right.comb(), (x @ g.delay() >> swap).feedback(mem=x, **boundary))


def test_Semicompact_checks_its_legs():
    T, Box = feedback.Ty, feedback.Box
    x, m = T("x"), T("m")
    X, Y, backward = Pair[T](x), Pair[T](x, x), Box("g", x, m)
    assert Semicompact(X, Y, Box("f", x @ m.delay(), x), backward, memory=m)
    with raises(AxiomError):
        Semicompact(X, Y, Box("f", x @ m, x), backward, memory=m)
    with raises(TypeError):
        Semicompact(x @ x, x @ x, Box("f", x, x), Box("g", x, x))
