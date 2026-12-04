from pytest import raises, warns

from discopy.feedback import *
from discopy.utils import AxiomError


def test_invalid_inputs():
    with raises(NotImplementedError):
        Ty('x').delay(-1)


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
        assert x.delay() == x.delay(2) == x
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
    for level in (closed.monoidal, closed.markov):
        z = level.Ty('z')
        F = level.Functor({z: compact.Ty('z')}, {}, cod=compact.Diagram)
        assert F(level.Eval(z << z).delay()) == F(level.Eval(z << z)).delay()


def test_generated_boxes_at_every_level():
    import pickle
    from discopy import compact, dataflow, frobenius, pivotal, ribbon
    from discopy.feedback import (
        balanced, biproduct, closed, comarkov, markov, symmetric)
    from discopy.neural import network
    from discopy.utils import dumps, factory_name, loads
    for module in (balanced, symmetric, markov, comarkov, biproduct, pivotal,
                   ribbon,
                   compact, frobenius, closed.monoidal, closed.balanced,
                   closed.symmetric, closed.markov, network,
                   dataflow.symmetric, dataflow.markov):
        diagram = getattr(module, "Diagram", getattr(module, "Network", None))
        for name in ("Feedback", "Trace"):
            cls = getattr(module, name)
            assert cls.__module__ == module.__name__ and cls.__doc__
            assert issubclass(cls, module.Box)
            assert issubclass(cls, globals()[name])
            assert factory_name(cls) == module.__name__.removeprefix(
                "discopy.") + "." + name
        assert diagram.Feedback is module.Feedback
    for module in (balanced, symmetric, markov, comarkov, biproduct,
                   dataflow.symmetric, dataflow.markov):
        x = module.Ty('x')
        f = module.Box('f', x @ x.delay(), x @ x)
        for box in (f.feedback(), module.Box('g', x @ x, x @ x).trace()):
            assert type(box).__module__ == module.__name__
            assert eval(repr(box), {module.__name__.split('.')[-1]: module,
                                    'feedback': __import__(
                                        'discopy.feedback').feedback,
                                    'dataflow': dataflow}) == box
            assert pickle.loads(pickle.dumps(box)) == box
            assert loads(dumps(box)) == box
    assert pivotal.Diagram.Trace is pivotal.Trace


def test_structural_boxes_have_no_time_step():
    from discopy.feedback import closed, markov
    from discopy.quantum.gates import CX, Copy, Match
    assert Copy().delay(2).time_step == Match().delay(2).time_step == 2
    assert Copy().delay(2).reset() == Copy()
    x, y = closed.markov.Ty('x'), closed.markov.Ty('y')
    copy = closed.markov.Copy(x).delay(42)
    assert copy.time_step is None and copy.dom == x.delay(42)
    assert copy.reset() == copy and str(copy) == "Copy(x.delay(42))"
    assert closed.markov.Box('f', x, x).delay(42).time_step == 42
    ev = closed.markov.Eval(x << y)
    assert ev.delay(2).time_step == 2 and ev.delay(2).reset() == ev
    assert CX.delay(2).time_step == 2 and CX.delay(2).reset() == CX


def test_structural_boxes_delay_through_their_arguments():
    import pickle
    from discopy import frobenius, pivotal
    from discopy.feedback import (
        balanced, biproduct, comarkov, markov, symmetric)

    def cases(module, *builds):
        x, y = module.Ty('x'), module.Ty('y')
        return [(build(x, y), build(x.d, y.d)) for build in builds]
    for box, delayed in (
            *cases(symmetric, symmetric.Swap,
                   lambda x, y: symmetric.Permutation(x @ y @ x, [2, 0, 1])),
            *cases(markov, lambda x, _: markov.Copy(x, 3),
                   lambda x, _: markov.Discard(x)),
            *cases(comarkov, lambda x, _: comarkov.Merge(x)),
            *cases(biproduct,
                   lambda x, _: biproduct.Matrix(x @ x, x, [[2], [1]]),
                   lambda x, _: biproduct.Noise(x)),
            *cases(balanced,
                   lambda x, y: balanced.Braid(x, y, is_dagger=True),
                   lambda x, _: balanced.Twist(x).dagger())):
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


def test_delayed_bubbles_are_boxes_and_delay_distributes_over_sums():
    import pickle
    from discopy import compact, feedback, frobenius, pivotal, ribbon
    from discopy.feedback import (
        balanced, biproduct, closed, comarkov, markov, symmetric)
    from discopy.utils import dumps, loads
    modules = (feedback, balanced, symmetric, markov, comarkov, biproduct,
               pivotal,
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


def test_Ty_has_canonical_instances():
    assert Ty.Box is Wire
    for law in Ty.axioms.values():
        if law.name != "str_transparency":  # a canonical wire is coloured
            assert law.canonical(), law


def test_delay_types():
    from discopy.feedback.closed.markov import Product, Ty, Unitype
    from discopy.utils import dumps, loads
    U = Ty(Unitype())
    x, y = Ty('x'), Ty('y')
    for typ in (x, x << y, y >> x, x ** y, x * y, x.product(y, x),
                Ty(Product()), U):
        delayed = typ.delay()
        assert delayed != typ and delayed.delay(-1) == typ
        assert delayed.delay(2) == typ.delay(3) and typ.d.d == typ.delay(2)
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
        Diagram.ev(z, y, left=False),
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
        assert delayed.to_drawing().dom == Drawing.id(delayed.dom).dom
        for box in delayed.boxes:
            assert eval(repr(box), Diagram.environment()) == box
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
    assert g.bubble(time_step=1) == g.bubble().delay() != g.delay().bubble()
    for time_step, error in ((-1, NotImplementedError), (1.5, TypeError)):
        with raises(error):
            cat.Box.from_tree(dict(f.to_tree(), time_step=time_step))
    assert cat.Arrow.Atom is cat.Box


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


def test_TraceTerm():
    from discopy.feedback import markov
    x, u, v = Ty('x'), Ty('u'), Ty('v')
    f = Box('f', x @ u @ v, x @ u @ v)
    a = Variable('a', x)
    term = (u @ v)(lambda w0, w1: Constant(f)(a, w0, w1))
    traced = TraceTerm(term.variables, term.body)
    assert traced.eval() == f.trace(2) and traced.cod == x
    with raises(ValueError):
        u.trace(lambda w: Constant(Box('g', u @ x, x @ u))(w, a))
    F = Functor({x: x @ x, u: u}, lambda box: Box(
        box.name.upper(), F(box.dom), F(box.cod)))
    h = Box('h', x @ u, x @ u)
    assert u.trace(lambda w: Constant(h)(a, w)).eval(F) == F(h.trace())
    x, u = markov.Ty('x'), markov.Ty('u')
    k = markov.Box('k', x @ u @ u, x @ u)
    a = markov.Variable('a', x)
    shared = u.trace(lambda w: markov.Constant(k)(a, w, w))
    assert isinstance(shared, markov.TraceTerm)
    assert shared.eval() == (
        x @ markov.Diagram.copy(u) >> k).trace()


def test_FeedbackTerm():
    from discopy import stream
    from discopy.feedback import symmetric as S

    def streams(term):
        ob = S.Functor(lambda x: stream.Ty.sequence(x.generator.reset().name),
                       cod=stream.Stream)
        F = S.Functor(ob, lambda f: stream.Stream.sequence(
            f.name, ob(f.dom), ob(f.cod)), cod=stream.Stream)
        return stream.up_to_memory(F(term.eval()))

    x, s, u = map(S.Ty, "xsu")
    f = S.Constant(S.Box('f', x @ s.d, x @ s))
    g, h = S.Constant(S.Box('g', x, x)), S.Constant(S.Box('h', x @ s.d, x @ s))
    binder = s.feedback(lambda b, t: f(b, t), dom=x)
    assert binder.eval() == f.box.feedback()
    with raises(ValueError):
        S.FeedbackTerm((), (S.Variable('t', s), ), S.Variable('t', s))
    tight = (x(lambda a: binder(g(a))), x(lambda a: binder.tighten(g(a))))
    assert tight[0].eval() != tight[1].eval()
    assert streams(tight[0]) == streams(tight[1])
    strong = (x @ x)(lambda a, b: s.feedback(lambda t: (g(a), h(b, t))))
    floated = S.Kappa(strong.variables, strong.body.strengthen())
    assert str(floated) == "(x @ x)(lambda a, b: (g(a), s.feedback(lambda t: "\
        "h(b, t))))"
    assert streams(strong) == streams(floated)
    k = S.Constant(S.Box('k', x @ s.d @ u.d, x @ s @ u))
    both = x(lambda a: (s @ u).feedback(lambda b, c, d: k(b, c, d))(a))
    slid = x(lambda a: both.body.func.slide([1, 0])(a))
    assert slid != both and slid.canonical_form() == both.canonical_form()
    assert streams(slid) == streams(both) != streams(x(lambda a: g(a)))
    nested = x(lambda a: s.feedback(lambda b, c: u.feedback(
        lambda e: k(b, c, e)))(a))
    assert nested.canonical_form().alpha_eq(both.canonical_form())
    for term in (both, slid, nested, strong, tight[1]):
        closed = term.closure()
        assert closed.eval().to_term() == closed.canonical_form()


def test_open_binders_slide_on_the_nose():
    from itertools import permutations
    from discopy.feedback import symmetric as S
    from discopy.monoidal import let
    x, s, u, v = map(S.Ty, "xsuv")
    f = S.Constant(S.Box('f', s.d @ u.d @ v.d, x))
    g = S.Constant(S.Box('g', x, x @ x))
    h, k, m = (S.Constant(S.Box(n, x, o)) for n, o in zip("hkm", (s, u, v)))

    def closed(slide):
        return (x @ x)(lambda a, w: let(g(w), lambda y, z: (s @ u @ v).feedback(
            lambda c, d, e: (f(c, d, e), h(z), k(a), m(y))).slide(slide)))
    forms = {closed(list(p)).canonical_form() for p in permutations(range(3))}
    assert len(forms) == 1
    form, = forms
    assert str(form) == "(x @ x)(lambda a, w: let(g(w), lambda y, z: "\
        "(s @ u @ v).feedback(lambda a, y, z, c, d, e: "\
        "(f(c, d, e), h(z), k(a), m(y)), dom=x @ x @ x)(a, y, z)))"
    for p in permutations(range(3)):
        assert closed(list(p)).eval().to_term() == form


def test_fix_and_gfix():
    from discopy.feedback import markov as M
    x = M.Ty('x')
    f, g = M.Constant(M.Box('f', x, x)), M.Constant(M.Box('g', x.d, x))
    traced, guarded = x.fix(lambda a: f(a)), x.gfix(lambda a: g(a))
    assert isinstance(traced, M.TraceTerm) and traced.cod == x
    assert isinstance(guarded, M.FeedbackTerm) and guarded.cod == x
    assert str(traced) == "x.fix(lambda a: f(a))"
    assert str(guarded) == "x.gfix(lambda a: g(a))"
    assert traced.eval() == (f.box >> M.Diagram.copy(x)).trace()
    assert guarded.eval() == (g.box >> M.Diagram.copy(x)).feedback()
    for term in (traced, guarded):
        assert term.eval().to_term() == term


def test_the_nest_of_n_wires_is_built_in_one_pass(monkeypatch):
    # next#541: the nest of n one-wire traces recursed once per wire and
    # each level rebuilt types of length n wire by wire, so it was quadratic.
    def nested(self, dom, cod, mem, left):
        """ The recursion the nest was built by, one wire split off. """
        size = len(mem)
        fed = self.dom[:size] if left else self.dom[len(self.dom) - size:]
        if size == 1:
            return self.feedback(dom=dom, cod=cod, mem=mem, left=left)
        if left:
            return nested(nested(
                self, fed[1:] @ dom, mem[1:] @ cod, mem[:1], True),
                dom, cod, mem[1:], True)
        return nested(nested(
            self, dom @ fed[:-1], cod @ mem[:-1], mem[-1:], False),
            dom, cod, mem[:-1], False)

    x, y, z = map(Ty, "xyz")
    for n in range(1, 5):
        mem = (x @ y @ z) ** n
        for left in (False, True):
            for fed in (mem, mem.delay()):
                f = Box('f', fed @ x if left else x @ fed,
                        mem @ y if left else y @ mem)
                assert f.feedback(mem=mem, left=left)\
                    == nested(f, x, y, mem, left)
    from discopy import monoidal
    cast, wires = monoidal.Ty.cast_wire, []
    monkeypatch.setattr(monoidal.Ty, "cast_wire", lambda self, obj: (
        wires.append(obj), cast(self, obj))[1])
    counts = []
    for n in (64, 512):
        f = Box('f', x ** (n + 1), x ** (n + 1))
        wires.clear()
        assert f.trace(n).dom == x
        counts.append(len(wires))
    assert counts[1] <= 8 * counts[0]
