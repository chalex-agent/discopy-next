from pytest import raises

from discopy.frobenius import *


def test_Functor_call():
    x = Ty('x')
    cup, cap = Cup(x, x.r), Cap(x.r, x)
    box1, box2 = Box('box', x, x), Box('box', x @ x, x @ x)
    spider = Spider(0, 2, x)
    F = Functor(lambda x: x @ x, {box1: box2})
    assert F(cup) == Id(x) @ cup @ Id(x.r) >> cup
    assert F(cap) == Id(x.r) @ cap @ Id(x) << cap
    assert F(box1) == box2
    assert F(box1.l) == box2.l and F(box1.r) == box2.r
    assert F(spider) == Cospan(x @ x, [], [0, 1, 0, 1])
    assert Equation(F(spider), spider @ spider >> Id(x) @ Swap(x, x) @ Id(x))
    with raises(TypeError):
        F(F)


def test_Functor_phased_spider():
    x = Ty('x')
    phased, box = Spider(1, 1, x, .5), Box('box', x, x)
    F = Functor({x: x}, {phased: box})
    assert F(phased) == box and F(Spider(1, 1, x)) == Spider(1, 1, x)
    assert Functor.id(Diagram)(phased) == phased
    assert not Equation(phased, Spider(1, 1, x, .25))
    spider = Spider(1, 2, x, .5)
    with raises(KeyError):
        Functor(lambda x: x, {})(spider)
    assert spider.to_hypergraph().boxes == (spider, )


def test_Spider_dagger():
    from discopy.lambek import pregroup
    x = Ty('x')
    phased, box = Spider(1, 1, x, .5), Box('box', x, x)
    F = Functor({x: x}, {phased: box})
    assert F(phased.dagger()) == F(phased).dagger() == box.dagger()
    for spider in (phased, Spider(2, 3, x, "$\\phi$")):
        dagger = spider.dagger()
        assert dagger.is_dagger and dagger.phase == spider.phase
        assert dagger.dagger() == spider and dagger.r == spider.r.dagger()
        assert dagger.unfuse() == spider.unfuse().dagger()
    assert eval(str(phased.dagger())) == phased.dagger()
    n = pregroup.Ty('n')
    word = pregroup.Spider(1, 2, n, "a")
    assert word.dagger().r == word.r.dagger()
    for spider in (Spider(1, 1, x, 0), Spider(1, 2, x, is_dagger=True)):
        assert not spider.is_dagger and spider.dagger().dagger() == spider
    assert Spider(1, 1, x, 0).dagger().is_cartesian
    assert Spider(1, 3, x, is_dagger=True).unfuse() == Spider(1, 3, x).unfuse()
    assert Spider(3, 1, x, 0).dagger().unfuse()\
        == Spider(1, 1, x, 0) >> Spider(1, 3, x).unfuse()


def test_Bubble_flags_rotate():
    x = Ty('x')
    f, g = Box('f', x, x), Box('g', x, x)
    noisy = f.bubble(is_affine=False).r
    assert not noisy.l.affine and Functor({x: x}, {f: g})(noisy) == (
        g.bubble(is_affine=False).r)


def test_Box_hash():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    assert f == f @ Id()
    assert hash(f) == hash(f @ Id())
    assert hash(f) == hash(Id() @ f)
    assert f @ Id() in {f}
    assert {f: 42}[f @ Id()] == 42
    s = Spider(1, 2, x)
    assert hash(s) == hash(s @ Id())


def test_spider_adjoint():
    n = Ty('n')
    one = Box('one', Ty(), n)
    two = Box('two', Ty(), n)
    diagram = one @ two >> Spider(2, 1, n)

    assert diagram.r == diagram.l == Spider(1, 2, n) >> two.r @ n >> one.r


def test_spider_factory():
    a, b, c = map(Ty, 'abc')
    ts = [a, a @ b, a @ b @ c]
    for i in range(5):
        for j in range(5):
            for t in ts:
                s = Diagram.spiders(i, j, t)
                for k, ob in enumerate(t):
                    assert all(map(ob.__eq__, s.dom[k::len(t)]))
                    assert all(map(ob.__eq__, s.cod[k::len(t)]))


def test_spiders_take_index():
    from discopy import abc
    x, y = Ty('x'), Ty('y')
    assert Spider(abc.Nat(2), abc.Nat(1), x) == Spider(2, 1, x)
    for typ in (x, x @ y):
        assert Diagram.spiders(abc.Nat(2), abc.Nat(0), typ)\
            == Diagram.spiders(2, 0, typ)


def test_spider_decomposition():
    n = Ty('n')

    assert Spider(0, 0, n).unfuse() == Spider(0, 1, n) >> Spider(1, 0, n)
    assert Spider(1, 0, n).unfuse() == Spider(1, 0, n)
    assert Spider(1, 1, n).unfuse() == Id(n)
    assert Spider(2, 1, n).unfuse() == Spider(2, 1, n)

    # 5 is the smallest number including both an even and odd decomposition
    assert Spider(5, 1, n).unfuse() == (Spider(2, 1, n) @ Spider(2, 1, n)
                                           @ Id(n) >> Spider(2, 1, n) @ Id(n)
                                           >> Spider(2, 1, n))


def test_unfuse_unfuses_the_spiders_of_a_cospan():
    x, y = Ty('x'), Ty('y')
    for diagram in (Spider(1, 4, x) @ y, Spider(1, 3, x) @ Spider(1, 3, y),
                    Diagram.spiders(1, 4, x @ y)):
        unfused = diagram.unfuse()
        assert Equation(diagram, unfused)
        assert all(box.legs.left.count(k) + box.legs.right.count(k) <= 3
                   for box in unfused.boxes for k in range(box.legs.apex))


def test_Sum():
    f = Box('f', 'x', 'x')
    assert Sum([f]) == f
    assert isinstance(f + f, Sum) and (f + f).terms == (f, f)
    image = Functor(lambda x: x, {f: f + f})(f)
    assert isinstance(image, Sum) and image.terms == (f, f)


def test_Spider_to_tree():
    from discopy.utils import dumps, loads
    x = Ty('x')
    for spider in (Spider(1, 2, x), Spider(2, 0, x, 0.5), Spider(0, 3, x).l,
                   Spider(1, 2, x, is_dagger=True)):
        assert loads(dumps(spider)) == spider
        assert loads(dumps(spider)).phase == spider.phase
        assert loads(dumps(spider)).is_dagger == spider.is_dagger


def test_Spider_repr():
    from discopy import frobenius
    x = Ty('x')
    assert repr(Spider(1, 2, x, 0.5))\
        == "frobenius.Spider(1, 2, frobenius.Ty(frobenius.Wire('x')), 0.5)"
    for spider in (Spider(1, 2, x, 0.5), Spider(2, 0, x, is_dagger=True),
                   Spider(0, 1, x, 0.25, is_dagger=True)):
        assert eval(repr(spider)) == spider


def test_Spider_loads_a_legacy_state_with_its_legs_and_type():
    x = Ty('x')
    for n_legs_in, n_legs_out in [(2, 1), (0, 3)]:
        old = Spider.__new__(Spider)
        old.__setstate__({
            '_name': 'Spider', '_data': None, '_dagger': False,
            '_dom': Nat(n_legs_in), '_cod': Nat(n_legs_out), '_boxes': [],
            '_layers': [], '_z': 0, '_typ': x})
        spider = Spider(n_legs_in, n_legs_out, x)
        assert old.name == spider.name and repr(old) == repr(spider)


def test_Wire_adjoints():
    from discopy.monoidal import Colour
    a, b = Colour('a'), Colour('b')
    x = Wire('x', dom=a, cod=b)
    for adjoint in (x.l, x.r):
        assert (adjoint.name, adjoint.dom, adjoint.cod) == ('x', b, a)
        assert adjoint.l == adjoint.r == x
    assert Ty(x).l == Ty(x).r == Ty(x.l) and Ty(x).l.dom == b
    assert Wire('y').l == Wire('y').r == Wire('y')


def test_Wire_modulo_windings():
    from pickle import dumps as pickle_dumps, loads as pickle_loads
    x = Wire('x')
    assert Wire('x', 1) == Wire('x', -1) == x and Wire('x', 1).l.l == x
    assert Functor({Ty('x'): Ty('y')}, {})(Ty(Wire('x', 1))) == Ty('y')
    wound = Wire('x')
    wound.z = 1
    assert pickle_loads(pickle_dumps(wound)) == x
    old = Wire.__new__(Wire)
    old.__setstate__({'name': 'x', '_z': 1, 'dom': None, 'cod': None})
    assert old == x
    from discopy.utils import dumps, loads
    assert loads(dumps(Ty(Wire('x', 1)))) == Ty('x')


def test_feedback_is_the_trace():
    x = Ty('x')
    f = Box('f', x @ x, x @ x)
    for traced in (f.feedback(), f.feedback(mem=x), f.trace(mem=x)):
        assert isinstance(traced, Diagram) and traced == f.trace()
    assert Equation(f.feedback(2, left=True), f.trace(2, left=True))


def test_Cospan():
    from pickle import dumps as pickle_dumps, loads as pickle_loads
    from discopy import frobenius
    from discopy.python import finset
    from discopy.utils import dumps, loads
    x, y = Ty('x'), Ty('y')
    f = Cospan(x @ y, [0, 1, 0], [1, 1])
    assert f.dom == x @ y @ x and f.cod == y @ y and f.size == 2
    assert f.legs == finset.Cospan([0, 1, 0], [1, 1])
    assert Cospan(x, [0], [0, 0]) == Spider(1, 2, x)
    assert Cospan(x, [0, 0], []) == Cup(x, x)
    assert Cospan(x, [], [0, 0]) == Cap(x, x)
    assert Cospan(x @ y, [0, 1], [1, 0]) == Swap(x, y)
    assert Cospan(y @ x, [1, 0], [1, 0]) == Id(x @ y)
    assert Cospan(y @ x, [1, 1], [1]) == Cospan(x @ y, [0, 0], [0])
    with raises(ValueError):
        Cospan(x, [1], [])
    assert f.dagger() == Cospan(y @ x, [0, 0], [1, 0, 1])
    assert Equation(f, f.to_spiders()) and Equation(f.dagger(), f[::-1])
    assert f.is_deterministic and not f.is_affine
    assert not Cospan(x, [], [0]).is_deterministic
    for box in (f, Cospan(x @ y, [], [], )):
        assert eval(repr(box), dict(frobenius=frobenius)) == box
        assert loads(dumps(box)) == box == pickle_loads(pickle_dumps(box))


def test_Cospan_fuse():
    x, y = Ty('x'), Ty('y')
    snake = x @ Cap(x, x) >> Cup(x, x) @ x
    assert snake.foliation() == Id(x)
    frobenius_law = Spider(1, 2, x) @ x >> x @ Spider(2, 1, x)
    assert frobenius_law.foliation() == Spider(2, 2, x)
    loop = Cap(x, x) >> Cup(x, x)
    assert loop.foliation() == Spider(0, 0, x) != Spider(0, 0, y)
    f, g = Cospan(x @ y, [0, 1, 0], [1, 1]), Cospan(y @ x, [0, 0], [1, 1, 0])
    assert Equation((f >> g).foliation(), f >> g)
    assert (f >> g).foliation().inside[0].generator == f.fuse(g)


def test_Layer_with_Cospan():
    from discopy import tensor
    x, y = Ty('x'), Ty('y')
    box = Box('f', x, y)
    assert Layer(Spider(1, 2, x), y, box).boxes_or_types == (
        Cospan(x @ y, [0, 1], [0, 0, 1]), box)
    assert Diagram.spiders(1, 2, x @ y) == Cospan(x @ y, [0, 1], [0, 1, 0, 1])
    assert Diagram.copy(x @ y) == Diagram.spiders(1, 2, x @ y)
    assert Diagram.from_cofunction([1, 0, 0], x @ y)\
        == Cospan(x @ y, [0, 1], [1, 0, 0])
    d = tensor.Dim(2)
    assert not tensor.Diagram.layer_factory.is_plumbing_box(
        tensor.Spider(1, 2, d))
    assert tensor.Diagram.layer_factory.is_plumbing_box(tensor.Swap(d, d))
    assert not Layer.is_plumbing_box(Spider(1, 1, x, .5))


def test_Cospan_Functor():
    from discopy import tensor
    x, y = Ty('x'), Ty('y')
    F = Functor({x: tensor.Dim(2), y: tensor.Dim(3)}, {}, cod=tensor.Diagram)
    f, g = Cospan(x @ y, [0, 1, 0], [1, 1]), Cospan(y @ x, [0, 0], [1, 1, 0])
    assert F(f).eval() == F(x @ Swap(y, x)).eval()\
        >> F(Spider(2, 0, x) @ Spider(1, 2, y)).eval()
    assert (F(f) >> F(g)).eval() == F(f.fuse(g)).eval()


def test_identity_spider_in_a_layer():
    """ A spider with one leg on each side merges into the plumbing of its
    layer as the identity it is, rather than as a diagram. """
    x = Ty('x')
    f = Box('f', x, x)
    diagram = x @ (f >> Spider(1, 1, x)) @ f
    assert diagram.dom == diagram.cod == x @ x @ x
    assert all(isinstance(component, (Ty, Box))
               and not isinstance(component, Spider)
               for layer in diagram.inside for component in layer)


def test_str_transparency_of_a_spider():
    """ A spider names no generator of its own, its string is a call on its
    type, so a spider reads back from its string. """
    x = Ty('x')
    spider = Spider(0, 0, x)
    assert spider.atoms() == [x]
    assert eval(str(spider), Diagram.str_environment(spider)) == spider



def test_str_transparency_of_a_packed_layer():
    """ A layer that packs a cospan beside a box prints as their tensor,
    which reads back as two layers: the same hypergraph, not the same
    diagram, so the law holds up to :meth:`Diagram.to_hypergraph`. """
    a = Ty('a')
    f, cospan = Box('f', a, a), Cospan(a @ a, [0, 1], [1])
    packed = Diagram((Layer(cospan, f), ), cospan.dom @ a, cospan.cod @ a)
    unpacked = eval(str(packed), Diagram.str_environment(packed))
    assert unpacked != packed
    assert unpacked.to_hypergraph() == packed.to_hypergraph()
    assert Diagram.str_transparency(packed)

def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)


def test_tensor_drops_a_whiskered_identity_spider():
    """ Whiskering a spider with one leg on each side leaves the identity,
    i.e. no layer, so that the tensor serialises, foliates and draws. """
    from discopy.utils import dumps, loads
    x = Ty('x')
    f, spider = Box('f', x, x), Spider(1, 1, x)
    for diagram in (spider @ f, f @ spider, (f >> spider) @ f):
        assert all(layer.boxes for layer in diagram.inside)
        assert loads(dumps(diagram)) == diagram
        assert diagram.foliation().foliation() == diagram.foliation()
        assert diagram.to_drawing().dagger().dagger() == diagram.to_drawing()
    assert spider @ f == x @ f and f @ spider == f @ x


def test_relational_machine_calculus():
    """ The examples of Barrett, Castle and Heijltjes (LICS 2024). """
    x, y = Ty('x'), Ty('y')
    E, F, R = Box('E', x, x), Box('F', x, x), Box('R', x, y)
    meet = x(lambda a: x.exists(
        lambda b: b << b.dagger() << F(a) << b.dagger() << E(a)))
    assert Equation(meet.eval(), Spider(1, 2, x) >> E @ F >> Spider(2, 1, x))
    M = x(lambda c: R(c))
    converse = (y @ x).exists(
        lambda a, b: b << a.dagger() << M << b << a.dagger())
    assert converse.dom == y and converse.cod == x
    assert Equation(converse.eval(), M.dagger().eval(), R.converse())
    gp, p = Box('gp', x @ x, y), Box('p', x @ x, y)
    clause = (x @ x @ x).exists(
        lambda u, v, w: p(u, v) << p(v, w) << gp(u, w).dagger())
    assert Equation(clause.eval(), gp.converse()
                    >> x @ Spider(0, 2, x) @ x >> p @ p)
    cells = (x @ y).exists(lambda u, v: v.at('a') << u.at('b')
                           << v.at('b').dagger() << u.at('a').dagger())
    assert cells.dom == x @ y and cells.cod == y @ x
    assert Equation(cells.eval(), Swap(x, y))
    with raises(TypeError):
        x(lambda a: a.dagger() << R(a))


def test_term_head_of_the_stack_is_the_first_wire():
    """ A kappa in a kappa binds the wires in order, as a kappa of two
    variables does at markov, where a kappa is only outermost. """
    from discopy import markov
    x, y = Ty('x'), Ty('y')
    g, d = Box('g', x @ y, x), Box('d', x, x @ y)
    nested = x(lambda a: y(lambda b: g(a, b)))
    assert nested.dom == x @ y and Equation(nested.eval(), g)
    assert Equation(x(lambda a: d(a)).eval(), d)
    assert str(nested) == "x(lambda a: y(lambda b: g(a, b)))"
    mx, my = markov.Ty('x'), markov.Ty('y')
    mg = markov.Constant(markov.Box('g', mx @ my, mx))
    lower = (mx @ my)(lambda a, b: mg(a, b))
    assert lower.eval().dom == mx @ my
    assert Equation(eval(str(lower), {"x": x, "y": y, "g": g}).eval(),
                    nested.eval(), g)
    a, b = Variable('a', x), Variable('b', y)
    assert (b << a).cod == y @ x and b << a == a >> b == b(a)
    assert str(nested.dagger()) == (
        "x.exists(lambda a: a << y.exists(lambda b: b << g(a, b).dagger()))")


def test_term_of_a_level_below_reads_here():
    from discopy import frobenius, markov
    mx, my = markov.Ty('x'), markov.Ty('y')
    mf, mg = markov.Box('f', mx, my), markov.Box('g', my @ my, mx)
    x, y = Ty('x'), Ty('y')
    f, g = Box('f', x, y), Box('g', y @ y, x)
    names = {"x": x, "y": y, "f": f, "g": g, "let": frobenius.let}
    for lower, diagram in [
            (mf @ mf >> mg, f @ f >> g),
            (markov.Diagram.copy(mx) >> mf @ mf >> mg,
             Spider(1, 2, x) >> f @ f >> g),
            (mf >> markov.Diagram.copy(my) >> mg, f >> Spider(1, 2, y) >> g),
            (mf @ mx >> markov.Diagram.discard(my) @ mx,
             f @ x >> Spider(1, 0, y) @ x)]:
        for term in (lower.to_term(), lower.to_term().normal_form()):
            assert Equation(eval(str(term), dict(names)).eval(), diagram)


def test_term_choice_and_failure():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    copy, zero = x(lambda a: a << a), TermBase.zero()
    assert (copy + copy).typing == copy.typing
    for term in (copy + zero, zero + copy, (zero << zero) + copy,
                 x.exists(lambda a: zero) + copy):
        assert term.typing == copy.typing and term.eval() == copy.eval()
        assert eval(str(term), {"x": x, "Choice": Choice}) == term
    assert zero.is_zero and (zero + zero).is_zero and not x(lambda a: a).star().is_zero
    assert (copy << zero).eval() == Sum((), x, x @ x)
    with raises(TypeError):
        copy + x(lambda a: f(a))


def test_term_normal_form_keeps_locations():
    x = Ty('x')
    push = x.exists(lambda u: u.at('a'))
    pop = x.exists(lambda w: w.at('a').dagger())
    assert push.normal_form().typing == push.typing
    assert Equation((pop << push.normal_form()).eval(), (pop << push).eval())
    assert push.normal_form().normal_form() == push.normal_form()
    shared = x.exists(lambda u: u.at('a').dagger() << u.dagger())
    assert Equation(shared.normal_form().eval(), shared.eval(), Spider(2, 0, x))
    assert shared.normal_form().typing == shared.typing


def test_term_axioms():
    """ Every law of a term that holds, on a few derandomised examples: the
    property matrix checks them on many. """
    from hypothesis import given, settings
    few = settings(
        max_examples=3, derandomize=True, database=None, deadline=None)
    def check(law):
        @few
        @given(law.strategy())
        def holds(arguments):
            assert law(**arguments), law
        holds()
    for law in TermBase.axioms.values():
        if law.applicable and not law.broken:
            check(law)


def test_term_phase():
    from discopy.quantum import zx
    x = Ty('x')
    fused = x.exists(lambda a: x.exists(
        lambda b: b << b.dagger() << a << a.dagger(), phase=.5), phase=.25)
    assert Equation(fused.eval(), Spider(1, 1, x, .75))
    for diagram in (zx.Z(1, 1, .25) >> zx.H, zx.X(2, 1, .5)):
        term = diagram.to_term()
        assert isinstance(term.eval(), zx.Diagram)
        assert Equation(term.eval(), diagram)
        assert Equation(term.dagger().eval(), diagram.converse())
        assert from_tree(term.to_tree()) == term
    with raises(ValueError, match="Expected 2 phases"):
        (x @ x).exists(lambda a, b: a << b, phase=.25)


def test_term_of_a_subclass():
    from discopy.lambek import pregroup
    from discopy.tensor import Box as TensorBox, Diagram as Tensor, Dim
    f = TensorBox('f', Dim(2), Dim(2, 3), list(range(12)))
    g = TensorBox('g', Dim(3, 2), Dim(2), list(range(12)))
    s = TensorBox('s', Dim(1), Dim(2), [0, 1])
    for diagram in (f >> Tensor.swap(Dim(2), Dim(3)) >> g, f, g, s):
        term = diagram.to_term()
        assert isinstance(term.eval(), Tensor)
        assert Equation(term.eval(), diagram)
        assert (term.eval().eval() == diagram.eval()).all()
        assert eval(str(term), {"Dim": Dim, "f": f, "g": g, "s": s}) == term
    copy = Dim(2)(lambda a: a << a)
    assert copy.dom == Dim(2) and copy.cod == Dim(2, 2)
    assert str(copy) == "Dim(2)(lambda a: a << a)"
    n, s = pregroup.Ty('n'), pregroup.Ty('s')
    words = pregroup.Box('f', n, s) >> pregroup.Box('g', s, n)
    assert isinstance(words.to_term().eval(), pregroup.Diagram)
    assert words.to_term().eval() == words
    loves = pregroup.Word('loves', n.r @ s @ n.l)
    for diagram in (loves, pregroup.Cup(n, n.r)):
        with raises(ValueError, match="of the type of its spider"):
            diagram.to_term()


def test_term_long_sequence_is_typed_once():
    x = Ty('x')
    variables = [Variable(f"v{i}", x) for i in range(300)]
    term = TermBase.id()
    for variable in variables:
        term = term >> variable
    assert term.cod == x ** 300 and term == Sequence(tuple(variables[::-1]))
    assert term.typing == Sequence(tuple(variables[::-1])).typing
    with raises(ValueError):
        variables[0].dagger().to_hypergraph({'': Ty()})


def test_Ty_is_a_closed_markov_type():
    from discopy import closed
    assert isinstance(Ty('x'), closed.markov.Ty)
    assert isinstance(Diagram.id(Ty('x')), closed.markov.Diagram)


def test_loops_of_a_cospan_in_any_order():
    x, y = Ty('x'), Ty('y')
    loop = lambda w: Spider(0, 0, w)
    assert (loop(x) @ loop(y)).foliation() == (loop(y) @ loop(x)).foliation()
    assert (x @ loop(y) @ loop(x)).foliation()\
        == (x @ loop(x) @ loop(y)).foliation()
    graph = loop(x).to_hypergraph()
    assert graph.make_left_monogamous() == graph
    assert graph.make_right_monogamous() == graph
