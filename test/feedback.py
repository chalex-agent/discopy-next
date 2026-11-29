from pytest import raises, warns

from discopy.feedback import *
from discopy.utils import AxiomError


def test_invalid_inputs():
    with raises(NotImplementedError):
        Ty('x').delay(-1)
    with raises(ValueError):
        HeadOb(Wire('x').delay())
    with raises(ValueError):
        TailOb(Wire('x').delay())


def test_trace_is_a_feedback_diagram():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x @ y, x @ y)
    for trace in (f.trace(), f.trace(left=True)):
        assert isinstance(trace, Trace) and isinstance(trace, Diagram)
        assert isinstance(trace >> trace, Diagram)
        assert trace.delay() == f.delay().trace(left=trace.left)
        assert trace.delay(2) == trace.delay().delay()
        assert trace.delay() >> trace.delay() == (trace >> trace).delay()


def test_feedback_with_a_memory_of_many_wires():
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f = Box('f', x @ (y @ z).delay(), x @ y @ z)
    for fb in (f.feedback(mem=y @ z), f.feedback(dom=x, cod=x, mem=y @ z)):
        assert fb == f.feedback(mem=z).feedback(mem=y)
        assert (fb.dom, fb.cod) == (x, x)
    assert f.feedback(mem=Ty()) == f


def test_delayed_Box_to_tree():
    from discopy.utils import dumps, loads
    x, y = Ty('x'), Ty('y')
    for box in (Box('f', x, y), Box('f', x, y, data=42).dagger()):
        for delayed in (box, box.delay(), box.delay(2)):
            assert loads(dumps(delayed)) == delayed
            assert loads(dumps(delayed)).time_step == delayed.time_step


def test_delay_keeps_the_attributes_of_a_box():
    from discopy import frobenius
    from discopy.feedback import markov
    x = markov.Ty('x')
    sample = markov.Box('sample', x, x, is_deterministic=False)
    F = markov.Functor({x: x}, {sample: markov.Box('g', x, x)})
    assert not sample.delay().is_deterministic
    assert F(sample.delay()) == F(sample).delay()
    f = frobenius.Box('f', frobenius.Ty('x'), frobenius.Ty('y'))
    assert f.r.delay() == f.delay().r
    drawn = Box('f', Ty('x'), Ty('y'), color='red', drawing_name='F')
    assert (drawn.delay().color, drawn.delay().drawing_name) == ('red', 'F')


def test_Feedback_to_tree():
    from discopy.utils import dumps, loads
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f = Box('f', x @ (y @ z).delay(), x @ y @ z)
    for fb in (f.feedback(mem=z), f.feedback(mem=y @ z), Feedback(f, mem=y @ z)):
        assert loads(dumps(fb)) == fb
        assert loads(dumps(fb)).mem == fb.mem


def test_Head_Tail_FollowedBy_to_tree():
    from discopy.utils import dumps, loads
    x, y = Ty(Wire('x', is_constant=False)), Ty('y')
    f = Box('f', x, y)
    for term in (x.head, x.tail, x.head.delay(), f.head, f.tail, f.tail.delay(2),
                 FollowedBy(x), FollowedBy(x, is_dagger=True).delay()):
        assert loads(dumps(term)) == term


def test_Head_Tail_dagger():
    from itertools import product
    from discopy.feedback import markov
    x, y = (Ty(Wire(name, is_constant=False)) for name in "xy")
    f, g = Box('f', x, y), Box('g', y, x)
    h = markov.Box('h', markov.Ty('x'), markov.Ty('y'))
    for arg, part, steps in product((f, f >> g, h), ("head", "tail"), (0, 2)):
        term = getattr(arg, part).delay(steps)
        dagger = getattr(arg.dagger(), part).delay(steps)
        assert term.dagger() == term[::-1] == dagger
        assert type(term.dagger()) is type(term)
        assert term.dagger().dagger() == term
    assert (f.head >> g.head).dagger() == g.dagger().head >> f.dagger().head


def test_trace_repr():
    from discopy import feedback
    trace = Box('f', 'x', 'x').trace()
    assert repr(trace) == "feedback.Trace(feedback.Box('f', "\
        "feedback.Ty(feedback.Wire('x')), feedback.Ty(feedback.Wire('x'))))"
    assert eval(repr(trace)) == trace
    assert repr(Box('f', 'x', 'x').trace(left=True)).endswith(", left=True)")


def test_trace_error():
    with raises(AxiomError):
        Box('f', 'x', 'y').trace()


def test_trace_out_of_range():
    from discopy import compact
    from discopy.matrix import Matrix
    from discopy.python import additive
    x = compact.Ty('x')
    f = compact.Box('f', x @ x, x @ x)
    g = additive.Function(lambda i, tag=0: (i, tag), (int, int), (int, int))
    for traced in (Box('f', 'x', 'x'), f, f.to_hypergraph(), f.to_drawing(),
                   Matrix[bool].swap(1, 1), g):
        for n in (3, -1):
            with raises(ValueError):
                traced.trace(n)


def test_trace_dagger():
    f = Box('f', 'x', 'x')
    assert f.trace().dagger() == f.dagger().trace()


def test_trace_vanishing():
    from discopy import compact, matrix, ribbon
    from discopy.python import additive, multiplicative

    x = compact.Ty('x')
    f = compact.Box('f', x @ x, x @ x)
    assert f.trace(0) == f
    assert f.to_hypergraph().trace(0) == f.to_hypergraph()
    assert f.to_map().trace(0) == f.to_map()
    assert f.to_drawing().trace(0) == f.to_drawing()

    y = ribbon.Ty('y')
    g = ribbon.Box('g', y @ y, y @ y)
    assert g.trace(0) == g

    assert matrix.Matrix[bool].swap(1, 1).trace(0)\
        == matrix.Matrix[bool].swap(1, 1)

    h = additive.Function(lambda i, tag=0: (i, tag), (int, int), (int, int))
    assert h.trace(0) == h

    k = multiplicative.Function(lambda i, j: (i, j), (int, int), (int, int))
    assert k.trace(0) == k


def test_Sum():
    f = Box('f', 'x', 'x')
    assert Sum([f]) == f
    assert isinstance(f + f, Sum) and (f + f).terms == (f, f)
    image = Functor(lambda x: x, {f: f + f})(f)
    assert isinstance(image, Sum) and image.terms == (f, f)


def test_trace_serialisation():
    from discopy.utils import dumps, loads
    from discopy.feedback import symmetric
    f = Box('f', 'x', 'x')
    for trace in (f.trace(), f.trace(left=True)):
        assert loads(dumps(trace)) == trace
    x = symmetric.Ty('x')
    swap = symmetric.Swap(x, x)
    assert loads(dumps(swap.trace(left=True))) == swap.trace(left=True)


def test_trace_foliation():
    x = Ty('x')
    f, g = Box('f', x @ x, x @ x), Box('g', x, x)
    beside, below = f.trace() @ g, f.trace() >> g
    assert beside.foliation().boxes == [f.trace(), g]
    assert len(beside.foliation()) == 1 and beside.depth() == 1
    assert below.foliation() == below and below.depth() == 2


def test_traced_is_deprecated():
    from discopy import feedback, traced
    with warns(DeprecationWarning):
        assert traced.Diagram is feedback.Diagram
    with warns(DeprecationWarning):
        assert traced.Trace is feedback.Trace


def test_feedback_forms():
    x, m = Ty('x'), Ty('m')
    f = Box('f', x @ m.delay(), x @ m)
    assert f.feedback() == f.feedback(1) == f.feedback(mem=m)\
        == f.feedback(cod=x) == f.feedback(dom=x, cod=x, mem=m)
    with raises(TypeError):
        f.feedback(1, mem=m)
    with raises(ValueError):
        f.feedback(3)


def test_trace_is_an_undelayed_feedback():
    x, m = Ty('x'), Ty('m')
    f, g = Box('f', x @ m, x @ m), Box('g', x @ m.delay(), x @ m)
    assert isinstance(f.feedback(), Trace) and f.feedback() == f.trace()
    assert isinstance(g.feedback(), Feedback)
    assert not isinstance(g.feedback(), Trace)
    assert str(f.trace(mem=m)) == "Trace(f)"
    assert str(g.feedback()) == "Feedback(g)"
    assert f.trace(dom=x, cod=x, mem=m) == f.trace()
    with raises(AxiomError):
        g.trace()
    with raises(AxiomError):
        Feedback(f)


def test_trace_checks_the_boundary_of_its_keyword_form():
    from discopy import compact
    x, y, z, m = map(Ty, "xyzm")
    f, g = Box('f', x @ m, y @ m), Box('g', m @ x, m @ y)
    h = compact.Box('h', *2 * [compact.Ty('x', 'm')])
    assert f.trace(dom=x, cod=y, mem=m) == f.trace()
    for traced, kwargs in (
            (f.trace, dict(dom=z, cod=y, mem=m)),
            (f.feedback, dict(dom=x, cod=z, mem=m)),
            (g.trace, dict(dom=y, cod=x, mem=m, left=True)),
            (Box('f', x @ y @ m, x @ y @ m).trace, dict(dom=z, mem=y @ m)),
            (h.feedback, dict(dom=compact.Ty('z'), mem=compact.Ty('m')))):
        with raises(AxiomError):
            traced(**kwargs)


def test_left_feedback():
    x, m = Ty('x'), Ty('m')
    f = Box('f', m.delay() @ x, m @ x)
    assert f.feedback(left=True) == Feedback(f, left=True)
    assert f.feedback(left=True).delay() == f.delay().feedback(left=True)
    assert str(f.feedback(left=True)) == "Feedback(f, left=True)"


def test_traced_category_feedback_is_its_trace():
    from discopy import compact
    x = compact.Ty('x')
    f = compact.Box('f', x @ x, x @ x).to_map()
    assert f.feedback() == f.feedback(mem=x) == f.feedback(1) == f.trace()
    assert f.feedback(mem=x, left=True) == f.trace(left=True)
    assert f.delay() is f
    with raises(TypeError):
        f.feedback(1, mem=x)


def test_every_trace_takes_the_keyword_form():
    from inspect import signature
    from discopy import ribbon
    from discopy.abc import FeedbackCategory
    from discopy.matrix import Matrix
    from discopy.python import Function

    class Sub(Matrix[bool]):
        def trace(self, n=1, left=False):
            return super().trace(n, left)

    for trace in (Matrix.trace, Function.trace, Sub.trace,
                  ribbon.Diagram.trace, Diagram.trace):
        assert list(signature(trace).parameters)\
            == ["self", "n", "left", "dom", "cod", "mem"]
        assert FeedbackCategory.keyword_form(trace) is trace
    f = Sub([[1, 1], [0, 0]], 2, 2)
    assert f.trace(mem=1) == f.trace() == Sub([[1]], 1, 1)
    assert f.trace(mem=1, left=True) == f.trace(left=True) == Sub([[0]], 1, 1)
    x = ribbon.Ty('x')
    g = ribbon.Box('g', x @ x, x @ x)
    assert g.trace(mem=x) == g.trace()
    assert g.trace(cod=x, left=True) == g.trace(left=True)
    with raises(TypeError):
        g.trace(1, mem=x)


def test_yanking():
    from discopy import compact, lens, para, pivotal
    from discopy.feedback import balanced, symmetric
    from discopy.abc import Nat, PivotalCategory
    from discopy.matrix import Matrix
    from discopy.testable import AxiomFailure
    from discopy.drawing import Drawing
    from discopy.python import Function, Ty as PythonTy
    from discopy.python.additive import Function as Additive
    from discopy.kleisli.additive import Channel
    from discopy.kleisli.monad import Powerset
    x, y = symmetric.Ty('x'), compact.Ty('y')
    assert symmetric.Diagram.yanking(x) and compact.Diagram.yanking(y)
    assert compact.CMap.yanking(y)
    for function in (Function, Additive, Channel[Powerset]):
        left, identity, right = function.yanking(PythonTy(int)).terms
        assert left(42) == identity(42) == right(42)
    assert para.Traced[Matrix[bool]].yanking(Nat(2))
    assert lens.Traced[Matrix[bool]].yanking(lens.Ty[Nat](Nat(1), Nat(2)))
    for planar in (Diagram, pivotal.Diagram, Drawing, PivotalCategory):
        assert planar.yanking() is NotImplemented
        assert "planar" in planar.yanking.__doc__
    with raises(AxiomFailure):
        balanced.Diagram.yanking(balanced.Ty('x'))


def test_types_without_wires_are_their_own_delay():
    from discopy import frobenius, monoidal, pivotal, rigid
    from discopy.feedback import symmetric
    from discopy.neural.network import Dims
    for x in (monoidal.Nat(2), rigid.Nat(2), Nat(2), symmetric.Nat(2),
              pivotal.Nat(2), frobenius.Nat(2), monoidal.Dim(2, 3),
              frobenius.Dim(2, 3), Dims(2, 3)):
        assert x.delay() == x.delay(2) == x.head == x.tail == x
    f = frobenius.Box('f', frobenius.Nat(1), frobenius.Nat(1))
    assert f.delay().dom == f.dom and f.delay().time_step == 1


def test_split_memory_bounds():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, x)
    with raises(ValueError):
        f.split_memory(mem=x @ y)
    with raises(ValueError):
        f.feedback(mem=x @ y)


def test_delayed_dagger():
    from discopy import feedback
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y, data=42)
    assert f.delay().dagger() == f.dagger().delay()
    assert f.delay().dagger().time_step == 1
    assert f.delay().dagger().dagger() == f.delay()
    for box in (f.delay().dagger(), f.dagger().delay(2)):
        assert eval(repr(box)) == box
    wire = Wire('x').delay().dagger()
    assert eval(repr(wire), {'feedback': feedback}).to_tree() == wire.to_tree()


def test_traced_wildcard_import():
    import warnings
    namespace = {}
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        exec("from discopy.traced import *", namespace)
    assert namespace['Box'] is Box and namespace['Trace'] is Trace


def test_delayed_pivotal_diagrams():
    from discopy import pivotal
    x = pivotal.Ty('x')
    cup, cap = pivotal.Cup(x, x.r), pivotal.Cap(x.r, x)
    snake = x @ cap >> cup @ x
    assert snake.delay() == x.d @ pivotal.Cap(x.r.d, x.d)\
        >> pivotal.Cup(x.d, x.r.d) @ x.d
    assert cup.delay().dagger() == cup.dagger().delay()
    f = pivotal.Box('f', x, x @ x)
    for g in (f.delay().dagger(), f.delay().r, f.delay().l):
        assert g.time_step == 1
    assert f.delay().dagger() == f.dagger().delay()
    assert f.delay().r == f.r.delay()
    for box in (f.delay().dagger(), f.delay().r.dagger()):
        assert eval(repr(box), {'pivotal': pivotal}) == box


def test_traced_levels_with_duals():
    from discopy import compact, frobenius, pivotal, ribbon
    for module in (pivotal, ribbon, compact, frobenius):
        x = module.Ty('x')
        f = module.Box('f', x @ x, x @ x)
        assert x.delay() != x and x.delay().r == x.r.delay()
        assert f.trace() == f.feedback() == module.Trace(f)
        assert f.trace(left=True) == module.Trace(f, left=True)
        assert f.trace().open_traces() == x @ module.Diagram.caps(x, x.r)\
            >> f @ x.r >> x @ module.Diagram.cups(x, x.r)
        assert module.Trace(f, mem=x @ x).open_traces()\
            == f.trace(2).open_traces()
        assert f.delay().trace() == f.trace().delay()
        g = module.Box('g', x @ x.delay(), x @ x)
        assert isinstance(g.feedback(), module.Feedback)
        assert not isinstance(g.feedback(), module.Trace)
        assert g.feedback().open_traces() == g.feedback()
        k = module.Box('k', x.delay() @ x @ x, x @ x @ x)
        nested = k.trace().feedback(mem=x, left=True)
        assert isinstance(nested, module.Feedback)
        assert nested.open_traces()\
            == k.trace().open_traces().feedback(mem=x, left=True)
    spider = frobenius.Spider(1, 2, frobenius.Ty('x'))
    assert spider.delay() == frobenius.Spider(1, 2, frobenius.Ty('x').d)


def test_stream_boxes_raise_into_a_codomain_without_streams():
    from discopy import frobenius
    from discopy.tensor import Dim, Tensor
    x = frobenius.Ty('x')
    f = frobenius.Box('f', x @ x, x @ x)
    F = frobenius.Functor(
        {x: Dim(2)}, {f: list(range(16))}, cod=Tensor[int])
    assert F(f.trace()) == F(f.trace().open_traces())
    assert F(f.delay()) == F(f)
    for box in (f.head, f.tail, frobenius.FollowedBy(x)):
        with raises(KeyError):
            F(box)


def test_time_stepped_wires_below_feedback():
    from discopy import compact, frobenius, pivotal
    from discopy.feedback import closed, markov
    x = markov.Ty('x')
    assert x.delay() != x and x.delay().inside[0].time_step == 1
    f = markov.Box('f', x @ x.delay(), x @ x)
    assert isinstance(f.feedback(), markov.Feedback)
    assert isinstance(markov.Box('g', x @ x, x @ x).trace(), markov.Trace)
    y = pivotal.Ty('y')
    assert y.delay().l == y.l.delay() and y.delay().l.l == y.delay()
    g = pivotal.Box('g', y @ y.delay(), y @ y)
    assert isinstance(g.feedback(), pivotal.Feedback)
    assert g.delay().time_step == 1
    assert frobenius.Ty('z').delay().r == frobenius.Ty('z').r.delay()
    y = closed.monoidal.Ty('y')
    g = closed.monoidal.Box('g', y @ y.delay(), y @ y)
    assert isinstance(g.feedback(), closed.monoidal.Feedback)
    assert g.delay().time_step == 1 and (y << y).delay() != y.d << y.d
    h = closed.monoidal.Box('h', y @ y, y @ y)
    traced = (h.curry() @ y >> closed.monoidal.Diagram.ev(y @ y, y)).trace()
    assert traced.to_compact() == (
        h.curry() @ y >> closed.monoidal.Diagram.ev(y @ y, y)
    ).to_compact().trace()
    c = h.curry()
    assert (c + c).to_compact() == c.to_compact() + c.to_compact()
    k = closed.monoidal.Box('k', y @ y.d, y @ y)
    g = k.curry() @ y.d >> closed.monoidal.Diagram.ev(y @ y, y.d)
    assert g.feedback(mem=y).to_compact() == g.to_compact().feedback(mem=y)
    for level in (closed.monoidal, closed.markov):
        z = level.Ty('z')
        F = level.Functor({z: compact.Ty('z')}, {}, cod=compact.Diagram)
        assert F(level.Eval(z << z).delay()) == F(level.Eval(z << z)).delay()


def test_FollowedBy_delay():
    x = Ty('x')
    for is_dagger in (False, True):
        fby = FollowedBy(x, is_dagger)
        assert fby.delay().delay() == fby.delay(2)\
            == FollowedBy(x, is_dagger, time_step=2)
        assert fby.delay(2).dom == fby.dom.delay(2)
        assert fby.delay(2).cod == fby.cod.delay(2)


def test_generated_boxes_at_every_level():
    import pickle
    from discopy import compact, frobenius, pivotal, ribbon
    from discopy.feedback import balanced, closed, comarkov, markov, symmetric
    from discopy.neural import network
    from discopy.utils import dumps, factory_name, loads
    for module in (balanced, symmetric, markov, comarkov, pivotal, ribbon,
                   compact, frobenius, closed.monoidal, closed.balanced,
                   closed.symmetric, closed.markov, network):
        diagram = getattr(module, "Diagram", getattr(module, "Network", None))
        for name in ("Feedback", "Trace", "FollowedBy", "Head", "Tail"):
            cls = getattr(module, name)
            assert cls.__module__ == module.__name__ and cls.__doc__
            assert issubclass(cls, module.Box)
            assert issubclass(cls, globals()[name])
            assert factory_name(cls) == module.__name__.removeprefix(
                "discopy.") + "." + name
        assert diagram.feedback_factory is module.Feedback
        assert diagram.head_factory is module.Head
    for module in (balanced, symmetric, markov, comarkov):
        x = module.Ty('x')
        f = module.Box('f', x @ x.delay(), x @ x)
        for box in (f.feedback(), f.head, f.tail, module.Box(
                'g', x @ x, x @ x).trace(), module.FollowedBy(x)):
            assert type(box).__module__ == module.__name__
            assert eval(repr(box), {module.__name__.split('.')[-1]: module,
                                    'feedback': __import__(
                                        'discopy.feedback').feedback}) == box
            assert pickle.loads(pickle.dumps(box)) == box
            assert loads(dumps(box)) == box
    assert pivotal.Diagram.trace_factory is pivotal.Trace


def test_Functor_sends_equal_heads_to_equal_images():
    """ The head and tail of a daggered wire are named after its string,
    which shows the dagger, so that they are not those of the wire it
    daggers, which a functor sends elsewhere (next#445). """
    x, y, z = map(Ty, "xyz")
    w = Ty(Wire('w', is_constant=False))
    F = Functor({x: y @ z, w: Ty(Wire('v', is_constant=False))}, {})
    types = [x.head, x[::-1].head, w.tail, w[::-1].tail, w.head]
    assert len(set(types)) == len(types)
    assert F(x.head) == (y @ z).head != (z[::-1] @ y[::-1]).head\
        == F(x[::-1]).head == F(x[::-1].head)
    assert F(w[::-1].tail) == F(w[::-1]).tail
    for term in types:
        assert eval(str(term), {'x': x, 'w': w}) == term


def test_heads_of_pivotal_types():
    import pickle
    from discopy import compact, frobenius, pivotal
    from discopy.utils import dumps, loads
    for module in (pivotal, compact, frobenius):
        x = module.Ty('x')
        assert isinstance(x.head.inside[0], module.Wire)
        assert x.head.l == x.l.head and x.head.r == x.r.head
        assert x.head.delay().tail == x.head
        f = module.Box('f', x, x @ x)
        assert type(f.head).__module__ == module.Diagram.head_factory.__module__
        assert f.head.dom == x.head and f.head.cod == (x @ x).head
        for term in (x.head, x.head.delay(), f.head):
            assert pickle.loads(pickle.dumps(term)) == term
            assert loads(dumps(term)) == term


def test_structural_boxes_have_no_time_step():
    from discopy.feedback import closed, markov
    from discopy.quantum.gates import CX, Copy, Match
    assert Copy().delay(2).time_step == Match().delay(2).time_step == 2
    assert Copy().delay(2).reset() == Copy()
    x, y = closed.markov.Ty('x'), closed.markov.Ty('y')
    copy = markov.Copy(x).delay(42)
    assert copy.time_step is None and copy.dom == x.delay(42)
    assert copy.reset() == copy and str(copy) == "Copy(x.delay(42))"
    assert Box('f', x, x).delay(42).time_step == 42
    ev = closed.markov.Eval(x << y)
    assert ev.delay(2).time_step == 2 and ev.delay(2).reset() == ev
    assert CX.delay(2).time_step == 2 and CX.delay(2).reset() == CX


def test_structural_boxes_delay_through_their_arguments():
    import pickle
    from discopy import frobenius, pivotal
    from discopy.feedback import balanced, comarkov, markov, symmetric
    x, y = symmetric.Ty('x'), symmetric.Ty('y')
    for box, delayed in (
            (symmetric.Swap(x, y), symmetric.Swap(x.d, y.d)),
            (symmetric.Permutation(x @ y @ x, [2, 0, 1]),
             symmetric.Permutation((x @ y @ x).d, [2, 0, 1])),
            (markov.Copy(x, 3), markov.Copy(x.d, 3)),
            (markov.Discard(x), markov.Discard(x.d)),
            (comarkov.Merge(x), comarkov.Merge(x.d)),
            (balanced.Braid(x, y, is_dagger=True),
             balanced.Braid(x.d, y.d, is_dagger=True)),
            (balanced.Twist(x).dagger(), balanced.Twist(x.d).dagger())):
        assert box.delay() == delayed and box.delay().time_step is None
        assert box.delay(2) == box.delay().delay()
        assert box.delay(2).reset() == box.delay(2)
        assert pickle.loads(pickle.dumps(box)) == box
    z = pivotal.Ty('z')
    for box in (pivotal.Cup(z, z.r), pivotal.Cap(z.r, z)):
        assert box.delay() == type(box)(z.d if box.left == z else z.r.d,
                                        z.r.d if box.left == z else z.d)
        assert pickle.loads(pickle.dumps(box)) == box
    w = frobenius.Ty('w')
    for is_dagger in (False, True):
        spider = frobenius.Spider(1, 2, w, .5, is_dagger=is_dagger)
        assert spider.delay() == frobenius.Spider(
            1, 2, w.d, .5, is_dagger=is_dagger)
        assert spider.delay().delay(-1) == spider
        assert pickle.loads(pickle.dumps(spider)) == spider


def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)


def test_delayed_bubbles_are_boxes_and_delay_distributes_over_sums():
    import pickle
    from discopy import compact, feedback, frobenius, pivotal, ribbon
    from discopy.feedback import balanced, closed, comarkov, markov, symmetric
    from discopy.utils import dumps, loads
    modules = (feedback, balanced, symmetric, markov, comarkov, pivotal,
               ribbon, compact, frobenius, closed.monoidal, closed.balanced,
               closed.symmetric, closed.markov)
    namespace = {module.__name__.split('.')[-1]: module for module in modules}
    for module in modules:
        x, y = module.Ty('x'), module.Ty('y')
        f, g = module.Box('f', x, y), module.Box('g', x, y)
        h = module.Box('h', y, y)
        F = module.Functor(lambda ob: ob, lambda box: box)
        bubble = f.bubble()
        delayed = bubble.delay()
        assert type(delayed) is type(bubble) and delayed.time_step == 1
        assert delayed.args == (f, ) and (delayed.dom, delayed.cod) == (
            x.d, y.d)
        assert delayed.reset() == bubble and delayed != f.delay().bubble()
        assert delayed == module.Bubble(f, time_step=1) == f.bubble(time_step=1)
        assert bubble.delay(2) == delayed.delay()
        assert delayed.dagger() == bubble.dagger().delay()
        assert (bubble >> h).delay() == delayed >> h.delay()
        assert F(delayed) == F(bubble).delay()
        assert eval(repr(delayed), namespace) == delayed
        assert eval(str(delayed), dict(f=f)) == delayed
        assert loads(dumps(delayed)) == delayed
        assert pickle.loads(pickle.dumps(delayed)) == delayed
        if hasattr(bubble, "rotate"):
            assert delayed.r == bubble.r.delay() and delayed.r.l == delayed
            assert loads(dumps(delayed.r)) == delayed.r
        assert (f + g).delay() == f.delay() + g.delay()
        assert ((f + g) >> h).delay() == (f + g).delay() >> h.delay()
        assert (f + g).delay(2) == (f + g).delay().delay()
        assert F((f + g).delay()) == F(f + g).delay()
    noisy = markov.Box('f', markov.Ty('x'), markov.Ty('x')).bubble(
        is_deterministic=False)
    assert not noisy.delay().is_deterministic


def test_functor_preserves_the_boundary_of_FollowedBy():
    x, y = (Ty(Wire(name, is_constant=False)) for name in "xy")
    F, identity = Functor({x: y}, {}), Functor(lambda t: t, lambda f: f)
    for fby in (FollowedBy(x), FollowedBy(x, is_dagger=True),
                FollowedBy(x, is_dagger=True).delay()):
        assert identity(fby) == fby
        assert (F(fby).dom, F(fby).cod) == (F(fby.dom), F(fby.cod))
    iso = FollowedBy(x) >> FollowedBy(x).dagger()
    assert F(iso) == FollowedBy(y) >> FollowedBy(y).dagger()


def test_Ty_has_canonical_instances():
    assert Ty.box_factory is Wire
    for law in Ty.axioms.values():
        if law.name != "str_transparency":  # a canonical wire is coloured
            assert law.canonical(), law


def test_to_compact():
    from discopy.feedback.closed.markov import Box, Coeval, Curry, Ty
    w, x, y, z = map(Ty, "wxyz")
    f = Box("f", x @ y, z)

    for left in (True, False):
        source = f.curry(left=left)
        target = source.to_compact()
        expected = (f >> Coeval(source.cod, left=left)).trace(
            left=not left)
        assert target == expected
        assert (target.dom, target.cod) == (source.dom, source.cod)

    h = Box("h", w @ x @ y, z)
    for left in (True, False):
        source = h.curry(n=2, left=left)
        assert source.to_compact() == (
            h >> Coeval(source.cod, left=left)).trace(
                n=2, left=not left)

    g = Box("g", z << y, x)
    assert (f.curry() >> g).to_compact() == f.curry().to_compact() >>\
        g.to_compact()

    nested = f.curry().curry().to_compact().to_map()
    assert sum(isinstance(box, Coeval) for box in nested.boxes) == 2
    assert not any(isinstance(box, Curry) for box in nested.boxes)


def test_delay_types():
    from discopy.feedback.closed.markov import Product, Ty, Unitype
    from discopy.utils import dumps, loads
    U = Ty(Unitype())
    x, y = Ty('x'), Ty('y')
    for typ in (x, x << y, y >> x, x ** y, x * y, x.product(y, x),
                Ty(Product()), U):
        delayed = typ.delay()
        assert delayed != typ and delayed.delay(-1) == typ == delayed.tail
        assert delayed.delay(2) == typ.delay(3) and delayed.head == Ty()
        assert typ.head.delay().head == Ty() and typ.d.d == typ.delay(2)
        assert eval(repr(delayed), Ty.environment()) == delayed
        assert loads(dumps(delayed)) == delayed
        assert hash(delayed) == hash(typ.delay().delay(-1).delay())
    assert U.delay() == (U >> U).delay() != U.delay() >> U.delay()
    assert (x << y).delay() != x.delay() << y.delay()
    assert (y >> x).delay() != y.delay() >> x.delay()
    assert (x ** y).delay() != x.delay() ** y.delay()
    assert (x * y).delay() != x.delay() * y.delay()
    assert (x << y).delay().inside[0].base == x
    assert str((x << y).delay()) == "(y >> x).d"
    assert str((x * y).delay(4)) == "(x * y).delay(4)"


def test_delay_diagrams():
    from discopy.drawing import Drawing
    from discopy.feedback.closed.markov import (
        Box, Copy, Diagram, Discard, Functor, Pack, Ty, Unpack)
    from discopy.utils import dumps, loads
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f = Box('f', x @ y, z)
    diagrams = [
        f.curry(), f.curry(left=False), Diagram.ev(z, y),
        Diagram.ev(z, y, left=False), Diagram.ev(z, y).dagger(),
        Pack(x * y), Unpack(x * y), Copy(x) >> x @ Discard(x)]
    for diagram in diagrams:
        delayed = diagram.delay()
        assert (delayed.dom, delayed.cod) == (
            diagram.dom.delay(), diagram.cod.delay())
        assert Diagram(delayed.inside, delayed.dom, delayed.cod) == delayed
        assert delayed != diagram and delayed.delay(-1) == diagram
        assert delayed.delay(2) == diagram.delay(3)
        assert loads(dumps(delayed)) == delayed
        assert Functor.id(Diagram)(delayed) == delayed
        assert delayed.to_compact() == diagram.to_compact().delay()
        assert delayed.to_drawing().dom == Drawing.id(delayed.dom).dom
        for box in delayed.boxes:
            assert eval(repr(box), Diagram.environment()) == box
    assert Diagram.ev(z, y).delay().dagger()\
        == Diagram.ev(z, y).dagger().delay()
    assert f.curry().delay().cod == (z << y).delay() != z.d << y.d
    assert f.curry().delay().arg == f


def test_Curry_of_no_wire_maps_as_its_argument():
    from discopy.feedback.closed.markov import Box, Curry, Diagram, Functor, Ty
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f = Box('f', x @ y, z)
    for left in (True, False):
        for curry, arg in [(Curry(f, 0, left), f),
                           (Curry(f, 0, left).delay(), f.delay())]:
            assert Functor.id(Diagram)(curry) == arg
            assert curry.to_compact() == arg.to_compact()
            assert curry.to_drawing() == arg.to_drawing()


def test_foliation_with_traces_and_permutations():
    from discopy.feedback.symmetric import (
        Box, Diagram, Equation, Permutation, Swap, Ty)
    from discopy import tensor
    x, y = Ty('x'), Ty('y')
    f, g, h = Box('f', x @ x, x @ x), Box('g', y @ x @ x, x), Box('h', x, x)
    F = tensor.Functor(
        {x: 2, y: 3},
        {f: list(range(16)), g: list(range(24)), h: [1, 2, 3, 4]},
        dom=Diagram)
    for diagram in [
            f.trace() @ h,
            h @ f.trace(left=True) >> Swap(x, x),
            Permutation(x @ y @ x, [1, 2, 0]) >> g,
            Swap(x, y) @ x >> y @ f.trace() @ x >> y @ h @ h]:
        foliated = diagram.foliation()
        assert foliated.boxes == diagram.boxes
        assert Equation(foliated, diagram)
        assert F(foliated) == F(diagram)
    assert len((f.trace() @ h).foliation()) == 1


def test_foliation_idempotence():
    """ States keep their offsets and plumbing composes, whatever the
    number of boxes in a layer. """
    from discopy.feedback.symmetric import (
        Box, Diagram, Equation, Layer, Swap, Trace, Ty)
    x, y = Ty('x'), Ty('y')
    s, t, u = Box('s', Ty(), x), Box('t', Ty(), y), Box('u', Ty(), x)
    f, g = Box('f', Ty(), x @ x @ x), Box('g', x, x)
    traced = Trace(Diagram((Layer(x, f), ), x, x @ x @ x @ x), left=False)
    for diagram in (s @ t @ u, s @ g @ u, s @ t >> Swap(x, y), traced):
        foliated = diagram.foliation()
        assert Equation(diagram, foliated)
        assert foliated.foliation() == foliated


def test_free_delay_category():
    import pickle
    from discopy.feedback import cat
    from discopy.utils import dumps, loads
    x, y = cat.Ob('x'), cat.Ob('y')
    f = cat.Box('f', x, y, data=[1]).delay(2)
    for term in (x.delay(), f, f >> f[::-1], f.bubble(name="b").delay()):
        assert loads(dumps(term)) == term
        assert pickle.loads(pickle.dumps(term)) == term
    assert f.delay(-2) == cat.Box('f', x, y, data=[1]) != f
    assert f.bubble().delay().args == (f, )
    with raises(NotImplementedError):
        f.delay(-3)
    with raises(TypeError):
        cat.Box('f', x, y, time_step=1.5)
    g = cat.Box('g', x, y)
    assert str(g.bubble().delay()) == "(g).bubble().d"
    assert eval(str(g.bubble().delay()), {'g': g}) == g.bubble().delay()
    for time_step, error in ((-1, NotImplementedError), (1.5, TypeError)):
        with raises(error):
            cat.Box.from_tree(dict(f.to_tree(), time_step=time_step))
    assert cat.Arrow.generator_factory is cat.Box


def test_draw_the_trace_of_ribbons():
    from discopy import config
    from discopy.feedback import balanced
    x = balanced.Ty('x')
    for left in (False, True):
        ribbon = balanced.Braid(x, x).trace(left=left).to_braided()
        drawing = ribbon.to_drawing()
        assert len(drawing.dom) == len(drawing.cod) == len(ribbon.dom) == 2
        braid = balanced.Braid(x, x).to_braided().to_drawing()
        assert drawing.width == braid.width + 1 + config.DRAWING_DEFAULT[
            "ribbon_width"]


def test_functor_into_matrix_delays_only_unmapped_boxes():
    from discopy.matrix import Matrix
    x = Ty('x')
    f = Box('f', x, x)
    ob = {x: 1, x.delay(): 1}
    assert Functor(ob, {f.delay(): [[2]]}, cod=Matrix[int])(f.delay())\
        == Matrix[int]([2], 1, 1)
    assert Functor(ob, {f: [[3]]}, cod=Matrix[int])(f.delay())\
        == Matrix[int]([3], 1, 1)
    assert Functor({x: 1}, {f: [[3]]}, cod=Matrix[int])((f >> f).delay())\
        == Matrix[int]([9], 1, 1)


def test_functor_into_function_resets_an_unmapped_delayed_wire():
    from discopy import python
    x = Ty('x')
    f = Box('f', x, x)
    F = Functor({x: int}, {f: lambda n: n + 1}, cod=python.Function)
    assert F(x.delay()) == F(x)
    assert F((f >> f).delay())(1) == 3


def test_functor_maps_a_delayed_wire_it_is_given():
    from discopy.matrix import Matrix
    x, y, z = map(Ty, "xyz")
    assert Functor({x: y, x.delay(): z}, {})(x.delay()) == z
    assert Functor({x: 1, x.delay(): 2}, {}, cod=Matrix[int])(x.delay())\
        == Matrix[int].ob(2)


def test_functor_keeps_the_whisker_of_a_nested_trace():
    x = Ty('x')
    f = Box('f', x @ x, x @ x)
    F = Functor(lambda ob: ob, lambda box: box)
    for d in [(f.trace() @ x).trace(), (x @ f.trace()).trace(),
              (f.trace() >> Box('g', x, x)).trace(left=True)]:
        assert F(d) == d


def test_drawing_name_of_a_delayed_exponential():
    from discopy.feedback.closed import markov, monoidal, symmetric
    for level in (monoidal, symmetric, markov):
        x, y = level.Ty('x'), level.Ty('y')
        assert (x >> y).delay().to_drawing().inside[0].name == "(x >> y).d"


def test_closed_markov_is_closed_symmetric():
    from discopy.feedback.closed import markov, symmetric
    x, y = markov.Ty('x'), markov.Ty('y')
    swap = markov.Swap(x, y).delay()
    assert isinstance(swap, symmetric.Swap) and isinstance(x, symmetric.Ty)
    assert isinstance(markov.Box('f', x, y).curry(), symmetric.Diagram)
