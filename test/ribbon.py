import pytest

from discopy.ribbon import *


def test_to_ribbons_width():
    x = Ty('x')

    # By default the two wires of each ribbon are four times closer.
    drawing = Diagram.twist(x).to_ribbons().to_drawing()
    dom = sorted(drawing.positions[n].x for n in drawing.dom_nodes)
    assert round(dom[1] - dom[0], 3) == 0.25

    # width=1 leaves the wires at the usual minimal width.
    drawing = Diagram.twist(x).to_ribbons(width=1).to_drawing()
    dom = sorted(drawing.positions[n].x for n in drawing.dom_nodes)
    assert round(dom[1] - dom[0], 3) == 1.0


def test_to_ribbons_default_and_zero_width():
    from discopy import config

    x = Ty('x')
    twist = Diagram.twist(x)

    # width=None pulls the default width from discopy.config.
    assert twist.to_ribbons() == twist.to_ribbons(
        config.DRAWING_DEFAULT["ribbon_width"])

    # width=0 returns the diagram as is, i.e. without dual rails.
    assert twist.to_ribbons(width=0) == twist


def test_to_ribbons_trace_width():
    x = Ty('x')

    # The looped ribbon of a trace stays compressed all the way around, even
    # though its wires are rotated (the adjoint keeps the region between).
    drawing = Braid(x, x).trace(left=True).to_ribbons().to_drawing()
    rows = {}
    for node, point in drawing.positions.items():
        if node.kind in ("box_dom", "box_cod"):
            rows.setdefault(round(point.y, 3), []).append(round(point.x, 3))
    for xs in rows.values():
        xs = sorted(xs)
        gaps = [round(xs[i + 1] - xs[i], 3) for i in range(len(xs) - 1)]
        assert gaps == [0.25, 1.0, 0.25]


def test_to_ribbons_gadgets():
    x = Ty('x')
    trace = Braid(x, x).trace(left=True)

    # Cups, caps, braids and twists each become a single dual rail box.
    boxes = trace.to_ribbons(width=None).boxes
    assert any(isinstance(b, DualRailCap) for b in boxes)
    assert any(isinstance(b, DualRailCup) for b in boxes)
    assert any(isinstance(b, DualRailBraid) for b in boxes)

    cup, = (b for b in boxes if isinstance(b, DualRailCup))
    assert len(cup.dom) == 4 and len(cup.cod) == 0
    assert isinstance(cup.dagger(), DualRailCap)


def test_to_ribbons_gadgets_eval_repr():
    x = Ty('x')
    boxes = Braid(x, x).trace(left=True).to_ribbons().boxes
    for box in boxes + [box.dagger() for box in boxes]:
        assert eval(repr(box), Diagram.environment()) == box


def test_to_ribbons_box():
    from discopy.balanced import double_rail
    x, y = Ty('x'), Ty('y')
    # A generator is doubled into a box on the rails of its ribbons.
    f, g = Box('f', x, x @ y), Box('g', x @ y, x)
    doubled, = f.to_ribbons(width=None).boxes
    assert doubled.dom == double_rail(x)
    assert doubled.cod == double_rail(x @ y)
    # It still composes with the doubled wires (and gadgets) around it.
    assert (f >> x @ Twist(y) >> g).to_ribbons(width=None)


def test_Kauffman(monkeypatch):
    monkeypatch.setattr(Ty, "l", property(lambda self: self))
    monkeypatch.setattr(Ty, "r", property(lambda self: self))
    x, A = Ty('x'), Box('A', Ty(), Ty())

    class Polynomial(Diagram):
        def braid(x, y):
            return (A @ x @ y) + (Cup(x, y) >> A.dagger() >> Cap(x, y))

    Kauffman = Functor(ob_map={x: x}, ar_map={}, cod=Polynomial)

    assert Kauffman(Braid(x, x))\
        == (A @ x @ x) + (Cup(x, x) >> A.dagger() >> Cap(x, x))


def test_rotate():
    x, y = Ty('x'), Ty('y')
    assert Twist(x).r == Twist(x.r)
    assert Braid(x, y).dagger().r == Braid(x.r, y.r).dagger()
    rotated = (Box('f', Ty(), y @ x) >> Braid(x, y).dagger()).r
    assert Diagram(rotated.inside, rotated.dom, rotated.cod) == rotated


def test_rotation_is_well_typed():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x @ y, x @ y)
    snake = Cap(x, x.r) @ x >> x @ Cup(x.r, x)
    for diagram in (f >> Braid(x, y), snake, f >> Twist(x) @ y,
                    f >> Twist(x)[::-1] @ y):
        for rotated in (diagram.r, diagram.l,
                        diagram.to_ribbons().r, diagram.to_ribbons().l):
            assert Diagram(rotated.inside, rotated.dom, rotated.cod)\
                == rotated
    assert DualRailCup(x @ x, y @ y, is_dagger=True).r\
        == DualRailCap(y.r @ y.r, x.r @ x.r, is_dagger=True)


def test_cup_joins_two_distinct_wires():
    from pytest import raises
    n = Ty('n')
    for i in range(2):
        with raises(ValueError, match="distinct"):
            Id(n @ n.r).cup(i, i)


def test_to_hypergraph():
    # A twist is not the identity: it stays a box of the hypergraph.
    x = Ty('x')
    assert Diagram.twist(x).to_hypergraph().boxes == (Diagram.twist(x), )


def test_functor_factory():
    x, y = Ty('x'), Ty('y')
    assert Diagram.functor_factory is Functor
    assert Diagram.functor_factory({x: y}, {})(Twist(x)) == Twist(y)
    assert Diagram.functor_factory({x: y}, {})(Braid(x, x)) == Braid(y, y)


def test_sum_factory():
    x = Ty('x')
    f = Box('f', x, x)
    assert Diagram.sum_factory is Sum and type(f + f) is Sum


def test_dual_rail_to_tree():
    """#168: DualRailCup and DualRailCap wrote no left or right, so a dual
    rail cup or cap could not be read back."""
    from discopy.utils import dumps, loads
    x = Ty('x')
    diagram = DualRail()(Cap(x, x.r) >> Cup(x, x.r))
    assert loads(dumps(diagram)) == diagram
    for box in (DualRailCup(x @ x, x.r @ x.r), DualRailCap(x @ x, x.r @ x.r)):
        for term in (box, box.dagger(), box.rotate()):
            assert loads(dumps(term)) == term
            assert loads(dumps(term)).is_dagger == term.is_dagger


def test_dual_rail_delay():
    x = Ty('x')
    for diagram in [Cup(x, x.r), Cap(x, x.l), Twist(x), Braid(x, x)]:
        assert diagram.delay().to_ribbons() == diagram.to_ribbons().delay()


def test_Bubble_to_ribbons():
    x = Ty('x')
    f = Box('f', x, x)
    assert f.bubble(name="N").to_ribbons() == f.to_ribbons().bubble(name="N")


def test_feedback_to_ribbons_is_built_from_its_argument():
    x = Ty('x')
    g = Box('g', x @ x, x @ x)
    rails = g.to_ribbons()
    assert Trace(g).to_ribbons(width=0) == Trace(g)
    assert (Trace(g) + Trace(g)).to_ribbons()\
        == Trace(g).to_ribbons() + Trace(g).to_ribbons()
    assert Trace(g).to_ribbons()\
        == (x @ Cap(x, x.r) >> g @ x.r >> x @ Cup(x, x.r)).to_ribbons()
    assert g.delay().to_ribbons() == rails.delay()


def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)


@pytest.mark.slow
def test_Tangle_against_the_toric_code():
    import random
    import numpy as np
    from discopy.group import Cyclic
    from discopy.hopf import (
        Double, GroupAlgebra, Representation, Functor as Rep, Intertwiner)
    D = Double(GroupAlgebra(Cyclic[2]))
    V = Representation[D].direct_sum([
        Representation[D].anyon(0, -1), Representation[D].anyon(1, -1)])
    x = Ty('x')
    F = Rep(ob_map={x: V}, ar_map={}, cod=Intertwiner[D])

    def ev(diagram):
        return F(diagram).eval(dtype=complex).array
    assert not np.allclose(ev(Twist(x)), ev(Id(x)))
    assert not np.allclose(ev(Braid(x, x)), ev(Braid(x, x)[::-1]))
    rng = random.Random(1)
    def build(n):
        d = Id(x @ x)
        for _ in range(n):
            cod = d.cod; k = rng.randrange(4)
            if k == 0 and len(cod) >= 2:
                i = rng.randrange(len(cod) - 1); b = Braid(cod[i:i+1], cod[i+1:i+2], is_dagger=rng.random() < .5)
                d >>= cod[:i] @ b @ cod[i+2:]
            elif k == 1 and len(cod):
                i = rng.randrange(len(cod)); t = Twist(cod[i:i+1]); t = t[::-1] if rng.random() < .5 else t
                d >>= cod[:i] @ t @ cod[i+1:]
            elif k == 2 and len(cod) < 4:
                i = rng.randrange(len(cod) + 1); w = x if rng.random() < .5 else x.r
                d >>= cod[:i] @ Cap(w, w.r) @ cod[i:]
            elif k == 3:
                ok = [i for i in range(len(cod) - 1) if cod[i].r == cod[i+1]]
                if ok:
                    i = rng.choice(ok); d >>= cod[:i] @ Cup(cod[i:i+1], cod[i+1:i+2]) @ cod[i+2:]
        return d

    shrunk = 0
    for _ in range(40):
        diagram = build(rng.randint(2, 7))
        tangle = Tangle(diagram)
        shrunk += len(tangle.generators) < len(diagram)
        assert np.allclose(ev(diagram), ev(tangle.generators))
        assert np.allclose(ev(diagram), ev(diagram.foliation()))
    assert shrunk


def test_ribbon_layer_reads_braid_words_as_plumbing():
    x, y = Ty('x'), Ty('y')
    word = BraidWord(x @ y, [1])
    assert Layer.is_plumbing_box(word)
    assert (word >> Twist(y) @ x).foliation()\
        == Tangle(Braid(x, y) >> Twist(y) @ x)


def test_ribbon_cups_and_caps_are_not_matchings():
    x = Ty('x')
    diagram = Cup(x, x.r) >> Cap(x, x.r)
    tangle, = diagram.foliation().boxes
    assert isinstance(tangle, Tangle)
    assert DualRail()(tangle)\
        == DualRail()(tangle.to_generators()).merge_layers()
    word = BraidWord(x @ x, [1, 1])
    assert DualRail()(word) == DualRail()(word.to_generators())


def test_Tangle_of_stacked_loops_is_a_fixed_point():
    from discopy.utils import dumps, loads
    x = Ty('x')
    loop = lambda w: Cap(w, w.r) >> Cup(w, w.r)
    tangle = Tangle(loop(x.r) >> loop(x))
    assert Tangle(tangle.generators).generators == tangle.generators
    assert loads(dumps(tangle)) == tangle


def test_Tangle_absorbs_a_braid_word_beside_it():
    x = Ty('x')
    tangle, word = Tangle(Twist(x)), BraidWord(x @ x, [1])
    for diagram in (tangle @ word, word @ tangle, tangle @ x @ word):
        assert len(diagram.inside) == 1
        assert isinstance(diagram.inside[0].boxes[0], Tangle)


def test_framed_reidemeister_1_and_braided_snakes(tmp_path):
    import numpy as np
    from discopy import balanced, monoidal, pivotal, rewrite, ribbon
    from discopy.group import Cyclic
    from discopy.hopf import (
        Double, GroupAlgebra, Representation, Functor as Rep, Intertwiner)

    D = Double(GroupAlgebra(Cyclic[3]))
    a, b = Ty('a'), Ty('b')
    Va = Representation[D].direct_sum([
        Representation[D].anyon(1, np.exp(2j * np.pi / 3)),
        Representation[D].anyon(2, np.exp(4j * np.pi / 3)),
    ])
    Vb = Representation[D].direct_sum([
        Representation[D].anyon(0, np.exp(2j * np.pi / 3)),
        Representation[D].anyon(1, 1),
    ])
    F = Rep(ob_map={a: Va, b: Vb}, ar_map={}, cod=Intertwiner[D])

    def ev(diagram):
        res = F(Id(diagram.dom)).eval(dtype=complex)
        for layer in diagram.inside:
            res = res >> F(
                Diagram((layer, ), layer.dom, layer.cod)).eval(dtype=complex)
        return res.array

    namespace = dict(ribbon=ribbon, pivotal=pivotal, monoidal=monoidal)
    for typ in (a, a @ b):
        for inverse in (False, True):
            for left in (False, True):
                step = Uncurl(typ, left=left, inverse=inverse)
                assert step.cod == (
                    Diagram.twist(typ)[::-1] if inverse
                    else Diagram.twist(typ))
                assert np.allclose(ev(step.dom), ev(step.cod))
                assert eval(repr(step), namespace) == step
                assert step.dagger().dagger() == step
                for t in (0, 0.5, 1):
                    assert step.frame(t).to_svg()
                    assert step.dagger().frame(t).to_svg()
                for cap in (True, False):
                    bs = BraidedUnsnake(
                        typ, left=left, cap=cap, inverse=inverse)
                    assert bs.cod == (
                        Diagram.twist(typ) if inverse
                        else Diagram.twist(typ)[::-1])
                    assert np.allclose(ev(bs.dom), ev(bs.cod))
                    assert eval(repr(bs), namespace) == bs
                    for t in (0, 0.5, 1):
                        assert bs.frame(t).to_svg()
            for cup in (False, True):
                uc = Uncross(typ, cup=cup, inverse=inverse)
                assert np.allclose(ev(uc.dom), ev(uc.cod))
                assert eval(repr(uc), namespace) == uc
                for t in (0, 0.5, 1):
                    assert uc.frame(t).to_svg()
                    assert uc.dagger().frame(t).to_svg()

    # Framing is preserved: a single curl normalises to Twist(a), not Id(a),
    # while opposite curls or a braided snake + curl cancel via Untwist.
    curl_pos = Uncurl(a).dom
    curl_neg = Uncurl(a, inverse=True).dom
    assert curl_pos.normalization().cod == Twist(a)
    assert curl_neg.normalization().cod == Twist(a)[::-1]
    assert isinstance(curl_pos.rewrite_to(Twist(a)).inside[0].steps[0], Uncurl)
    assert isinstance(
        Uncross(a).dom.rewrite_to(Uncross(a).cod).inside[0].steps[0], Uncross)

    for pair in (curl_pos >> curl_neg, BraidedUnsnake(a).dom >> curl_pos):
        rw = pair.normalization()
        assert rw.cod == Id(a)
        assert all(
            type(step).__origin__ is not rewrite.Step
            for layer in rw.inside for step in layer.steps)
        assert any(
            isinstance(step, balanced.Untwist)
            for layer in rw.inside for step in layer.steps)
        assert len(rw.frames(tween=4)) > 1
    path = tmp_path / "ribbon-cancel.gif"
    (curl_pos >> curl_neg).normalization().to_gif(tween=4, path=str(path))
    assert path.exists() and path.stat().st_size > 0
