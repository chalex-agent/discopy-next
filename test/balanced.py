from discopy import balanced, symmetric
from discopy.balanced import *


def test_repr():
    x = Ty('x')
    assert repr(Twist(Ty('x')))\
        == "balanced.Twist(balanced.Ty(monoidal.Wire('x')))"
    assert repr(Twist(Ty('x')).dagger())\
        == "balanced.Twist(balanced.Ty(monoidal.Wire('x'))).dagger()"


def test_double_rail():
    x = Ty('x')
    # Doubling puts a shared Ribbon region between the two rails of a wire,
    # gray by default, carrying both the colour and the width of the ribbon.
    rail = double_rail(x, .25)
    left, right = rail.inside
    assert len(rail) == 2
    assert left.cod is right.dom == Ribbon("gray", width=.25)


def test_double_rail_colour():
    x = Ty('x')
    rail = double_rail(x, .25, colour="red")
    assert rail.inside[0].cod == Ribbon("red", width=.25)


def test_double_rail_colour_callable():
    x = Ty('x')
    rail = double_rail(x, colour=lambda ob: ob.name.upper())
    assert rail.inside[0].cod.name == "X"


def test_ribbon_survives_adjoint():
    from discopy.pivotal import Ty as PivotalTy
    x = PivotalTy('x')
    # The adjoint reverses the two rails and swaps the sides of each object,
    # so the pair stays one colour region of the same colour and width.
    rail = double_rail(x, .25, colour="red")
    ribbon = rail.inside[0].cod
    adjoint = rail.r
    assert adjoint.inside[0].cod is ribbon is adjoint.inside[1].dom


def test_to_braided_width():
    x, y = Ty('x'), Ty('y')

    # By default the two wires of each ribbon are four times closer.
    drawing = Diagram.twist(x @ y).to_braided().to_drawing()
    dom = sorted(drawing.positions[n].x for n in drawing.dom_nodes)
    gaps = [round(dom[i + 1] - dom[i], 3) for i in range(len(dom) - 1)]
    assert gaps == [0.25, 1.0, 0.25]

    # width=1 leaves the wires at the usual minimal width.
    drawing = Diagram.twist(x @ y).to_braided(width=1).to_drawing()
    dom = sorted(drawing.positions[n].x for n in drawing.dom_nodes)
    gaps = [round(dom[i + 1] - dom[i], 3) for i in range(len(dom) - 1)]
    assert gaps == [1.0, 1.0, 1.0]


def test_dual_rail_braid_and_twist():
    x, y = Ty('x'), Ty('y')

    # A swap of two ribbons becomes a single DualRailBraid, not four braids,
    # and a twist becomes a single DualRailTwist.
    braid, = Braid(x, y).to_braided(width=None).boxes
    assert isinstance(braid, DualRailBraid)
    assert braid.dom == double_rail(x @ y) and braid.cod == double_rail(y @ x)
    assert braid.dagger().dom == braid.cod and braid.dagger().cod == braid.dom

    twist, = Diagram.twist(x).to_braided(width=None).boxes
    assert isinstance(twist, DualRailTwist)
    assert twist.dom == twist.cod == double_rail(x)


def test_dual_rail_then():
    """S1-5 of #445: a dual rail encoding sends structure to boxes, so its
    maps do not determine it and it composes, on either side, with no
    functor but the identity."""
    from pytest import raises
    from discopy import compact, ribbon
    from discopy.utils import AxiomError
    for module in (balanced, symmetric, ribbon, compact):
        D = module.DualRail()
        x, y = module.Ty('x'), D.cod.ob('y')
        before = module.Functor({x: x}, {})
        after = D.cod.functor_factory({y: y}, {})
        name = module.__name__.removeprefix("discopy.")
        for left, right in [(D, after), (before, D)]:
            with raises(AxiomError, match=rf"^{name}\.DualRail composes with "
                        r"no functor .* E\(D\(f\)\)"):
                left >> right
        assert D >> D.cod.functor_factory.id(D.cod) is D
        assert module.Functor.id(D.dom) >> D is D
    with raises(AxiomError, match="composes with no functor"):
        DualRail() >> DualRail(colour="red")


def test_to_braided_default_and_zero_width():
    from discopy import config

    x = Ty('x')
    twist = Diagram.twist(x)

    # width=None pulls the default width from discopy.config.
    assert twist.to_braided() == twist.to_braided(
        config.DRAWING_DEFAULT["ribbon_width"])

    # width=0 returns the diagram as is, i.e. without dual rails.
    assert twist.to_braided(width=0) == twist


def test_functor_twist_dagger():
    twist = Twist(Ty('x')).dagger()
    assert Functor(ob_map=lambda x: x, ar_map=lambda f: f)(twist) == twist


def test_to_hypergraph():
    # A twist is not the identity: it stays a box of the hypergraph and of
    # the map, where a symmetric category has no twist but the identity.
    from discopy import symmetric
    x, y = Ty('x'), Ty('y')
    for convert in (Diagram.to_hypergraph, Diagram.to_map):
        assert convert(Twist(x)).boxes == (Twist(x), )
        assert convert(Diagram.twist(x @ y)).boxes == (
            Braid(x, y), Twist(y), Twist(x), Braid(y, x))
    for representation in (Hypergraph, CMap):
        assert representation.twist(x).boxes == (Twist(x), )
    assert symmetric.Hypergraph.twist(x) == symmetric.Hypergraph.id(x)
    assert symmetric.CMap.twist(x) == symmetric.CMap.id(x)


def test_Twist_to_tree():
    from discopy.utils import dumps, loads
    x = Ty('x')
    for twist in (Twist(x), Twist(x).dagger()):
        assert loads(dumps(twist)) == twist
        assert loads(dumps(twist)).is_dagger == twist.is_dagger


def test_dual_rail_to_tree():
    """#168: no dual rail diagram round-tripped, DualRailBraid and
    DualRailTwist falling through to cat.Box.from_tree."""
    from discopy.utils import dumps, loads
    x, y = Ty('x'), Ty('y')
    diagram = DualRail()(Braid(x, y) >> Twist(y) @ x)
    assert loads(dumps(diagram)) == diagram
    for box in (DualRailBraid(x @ x, y @ y), DualRailTwist(x @ x)):
        for term in (box, box.dagger()):
            assert loads(dumps(term)) == term
            assert loads(dumps(term)).is_dagger == term.is_dagger


def test_dual_rail_keeps_twist_dagger():
    x = Ty('x')
    twist = Twist(x)
    assert twist.dagger().to_braided().boxes[0].is_dagger
    assert twist.dagger().to_braided() == twist.to_braided().dagger()


def test_trace_to_braided():
    """B78 of #31: the dual rail of a trace is the trace of the doubled
    wires, a balanced diagram with no twist, at the symmetric level too."""
    from discopy.feedback import balanced, symmetric
    for module in (balanced, symmetric):
        z = module.Ty('z')
        g = module.Box('g', z @ z, z @ z)
        rails = double_rail(z @ z)
        image = g.trace().to_braided()
        assert isinstance(image, balanced.Diagram)
        assert image == balanced.Box('g', rails, rails).trace(n=2)


def test_dual_rail_delay():
    """The dual rail of a delay is the delay of the dual rail, its boxes
    being built from their arguments, as for twists and braids."""
    from discopy.feedback.balanced import Braid, Twist, Ty
    x, y = Ty('x'), Ty('y')
    for diagram in [Twist(x).dagger(), Braid(x, y) >> Twist(y) @ x]:
        assert diagram.delay().to_braided() == diagram.to_braided().delay()


def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)


def test_Untwist(tmp_path):
    from discopy import monoidal
    x, y = Ty('x'), Ty('y')
    namespace = dict(balanced=balanced, monoidal=monoidal)
    for typ in (x, x @ y):
        for inverse in (False, True):
            step = Untwist(typ, inverse=inverse)
            assert step.cod == Id(typ)
            assert step.dagger().dagger() == step
            assert eval(repr(step), namespace) == step
            assert eval(repr(step.dagger()), namespace) == step.dagger()
            for t in (0, 0.25, 0.5, 0.75, 1):
                assert step.frame(t).to_svg()
                assert step.dagger().frame(t).to_svg()
            assert step.frame(0) == step.dom.to_drawing()
            assert step.frame(1) == step.cod.to_drawing()
            assert step.frame(0.5).height == step.dom.to_drawing().height / 2
    whiskered = y @ Twist(x) >> y @ Twist(x)[::-1]
    assert whiskered.rewrite_to(Id(y @ x)) == Untwist(x).whisker(left=y)
    path = tmp_path / "untwist.gif"
    Untwist(x).to_gif(tween=4, path=str(path))
    assert path.exists() and path.stat().st_size > 0
