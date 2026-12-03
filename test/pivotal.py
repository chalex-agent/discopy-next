from pytest import importorskip, raises

from discopy.utils import AxiomError
from discopy.pivotal import *


def test_trace():
    with raises(AxiomError):
        Box('f', 'x', 'y').trace()


def test_Sum():
    f = Box('f', 'x', 'x')
    assert Sum([f]) == f
    assert isinstance(f + f, Sum) and (f + f).terms == (f, f)
    image = Functor(lambda x: x, {f: f + f})(f)
    assert isinstance(image, Sum) and image.terms == (f, f)


def test_Box_is_traced():
    from discopy import feedback
    x = Ty('x')
    assert isinstance(Box('f', x, x), feedback.Box)


def test_subs_keeps_winding_number_and_time_step():
    phi = importorskip("sympy").Symbol("phi")
    from discopy.lambek.pregroup import Ty as P, Word
    x = Ty('x')
    f = Box('f', x, x @ x, data=phi)
    assert f.delay().r.subs(phi, 1) == f.subs(phi, 1).delay().r
    assert f.lambdify(phi)(1).r[::-1] == f.r[::-1].lambdify(phi)(1)
    n, s = P('n'), P('s')
    word = Word('w', n @ s, dom=n.r, data=phi)
    assert word.l.subs(phi, 1) == Word('w', n @ s, dom=n.r, data=1).l


def test_Bubble_rotate():
    x, y = Ty('x'), Ty('y')
    bubble = Box('f', x, y).bubble()
    assert bubble.r.z == bubble.l.z == 1 and bubble.r.r == bubble


def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)



def test_TemperleyLieb_against_compact_hypergraphs():
    import random
    from discopy import compact

    def build(steps):
        x, y = Ty('x'), Ty('y')
        result = Id(x @ y)
        for kind, i, atom in steps:
            cod = result.cod
            if kind == "cup" and i + 1 < len(cod) and cod[i].r == cod[i + 1]:
                cup = Cup(cod[i:i + 1], cod[i + 1:i + 2])
                result >>= cod[:i] @ cup @ cod[i + 2:]
            elif kind == "cap" and i <= len(cod):
                wire = (x, y)[atom]
                result >>= cod[:i] @ Cap(wire, wire.r) @ cod[i:]
        return result

    def to_compact(diagram):
        unfolded = Id(diagram.dom)
        for layer in diagram.inside:
            unfolded >>= layer[0].to_generators()\
                if isinstance(layer[0], TemperleyLieb)\
                else Diagram((layer, ), layer.dom, layer.cod)
        return eval(repr(unfolded).replace("pivotal.", "compact."),
                    {"compact": compact})

    rng, fused = random.Random(0), 0
    for _ in range(300):
        diagram = build([(rng.choice(["cup", "cap"]), rng.randint(0, 4),
                          rng.randint(0, 1)) for _ in range(rng.randint(2, 7))])
        result = diagram.foliation()
        fused += any(isinstance(layer[0], TemperleyLieb)
                     for layer in result.inside)
        assert compact.Equation(to_compact(diagram), to_compact(result))
    assert fused > 50
    x = Ty('x')
    assert not compact.Equation(
        to_compact(Cap(x, x.r) >> Cup(x, x.r)), to_compact(Id(Ty())))


def test_TemperleyLieb_loops():
    x, y = Ty('x'), Ty('y')
    loop = lambda w: Cap(w, w.r) >> Cup(w, w.r)
    nested = Cap(x, x.r) >> x @ loop(y) @ x.r >> Cup(x, x.r)
    assert nested.foliation() == TemperleyLieb(
        Ty(), Ty(), [], [(0, [(x, [(y, [])])])])
    assert nested.foliation() != (loop(x) @ loop(y)).foliation()
    assert (loop(x) @ loop(y)).foliation() == (loop(y) @ loop(x)).foliation()
    assert (x @ loop(y)).foliation() != (loop(y) @ x).foliation()
    assert loop(x).foliation() != loop(x.r).foliation()
    above = Cup(x, x.r) @ loop(y) >> Cap(x, x.r)
    below = loop(y) @ Cup(x, x.r) >> Cap(x, x.r)
    assert above.foliation() == below.foliation()
    for diagram in (nested, above, x @ loop(y) @ x.r >> Cup(x, x.r)):
        value, = diagram.foliation().boxes
        assert value.to_generators().foliation() == value
        assert value[::-1] == value.to_generators()[::-1].foliation()
        assert value.r == value.to_generators().r.foliation()

