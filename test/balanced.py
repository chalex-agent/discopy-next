from importlib import import_module

from pytest import mark, raises

from discopy import balanced, feedback, symmetric
from discopy.balanced import *


def test_repr():
    X = Ty("X")
    assert repr(Twist(Ty("X")))\
        == "balanced.Twist(balanced.Ty(monoidal.Wire('X')))"
    assert repr(Twist(Ty("X")).dagger())\
        == "balanced.Twist(balanced.Ty(monoidal.Wire('X'))).dagger()"


def test_double_rail():
    X = Ty("X")
    # Doubling puts a shared Ribbon region between the two rails of a wire,
    # gray by default, carrying both the colour and the width of the ribbon.
    rail = double_rail(X, .25)
    left, right = rail.inside
    assert len(rail) == 2
    assert left.cod is right.dom == Ribbon("gray", width=.25)


def test_double_rail_colour():
    X = Ty("X")
    rail = double_rail(X, .25, colour="red")
    assert rail.inside[0].cod == Ribbon("red", width=.25)


def test_double_rail_colour_callable():
    X = Ty("X")
    rail = double_rail(X, colour=lambda ob: ob.name.lower())
    assert rail.inside[0].cod.name == "x"


def test_ribbon_survives_adjoint():
    from discopy.pivotal import Ty as PivotalTy
    x = PivotalTy("x")
    # The adjoint reverses the two rails and swaps the sides of each object,
    # so the pair stays one colour region of the same colour and width.
    rail = double_rail(x, .25, colour="red")
    ribbon = rail.inside[0].cod
    adjoint = rail.r
    assert adjoint.inside[0].cod is ribbon is adjoint.inside[1].dom


def test_to_braided_width():
    X, Y = map(Ty, "XY")

    # By default the two wires of each ribbon are four times closer.
    drawing = Diagram.twist(X @ Y).to_braided().to_drawing()
    dom = sorted(drawing.positions[n].x for n in drawing.dom_nodes)
    gaps = [round(dom[i + 1] - dom[i], 3) for i in range(len(dom) - 1)]
    assert gaps == [0.25, 1.0, 0.25]

    # width=1 leaves the wires at the usual minimal width.
    drawing = Diagram.twist(X @ Y).to_braided(width=1).to_drawing()
    dom = sorted(drawing.positions[n].x for n in drawing.dom_nodes)
    gaps = [round(dom[i + 1] - dom[i], 3) for i in range(len(dom) - 1)]
    assert gaps == [1.0, 1.0, 1.0]


def test_dual_rail_braid_and_twist():
    X, Y = map(Ty, "XY")

    # A swap of two ribbons becomes a single DualRailBraid, not four braids,
    # and a twist becomes a single DualRailTwist.
    braid, = Braid(X, Y).to_braided(width=None).boxes
    assert isinstance(braid, DualRailBraid)
    assert braid.dom == double_rail(X @ Y) and braid.cod == double_rail(Y @ X)
    assert braid.dagger().dom == braid.cod and braid.dagger().cod == braid.dom

    twist, = Diagram.twist(X).to_braided(width=None).boxes
    assert isinstance(twist, DualRailTwist)
    assert twist.dom == twist.cod == double_rail(X)


def test_dual_rail_then():
    """S1-5 of #445: a dual rail encoding sends structure to boxes, so its
    maps do not determine it and it composes, on either side, with no
    functor but the identity."""
    from pytest import raises
    from discopy import compact, ribbon
    from discopy.utils import AxiomError
    for module in (balanced, symmetric, ribbon, compact):
        D = module.DualRail()
        X, y = module.Ty("X"), D.cod.ob("y")
        before = module.Functor({X: X}, {})
        after = D.cod.Functor({y: y}, {})
        name = module.__name__.removeprefix("discopy.")
        for left, right in [(D, after), (before, D)]:
            with raises(AxiomError, match=rf"^{name}\.DualRail composes with "
                        r"no functor .* E\(D\(f\)\)"):
                left >> right
        assert D >> D.cod.Functor.id(D.cod) is D
        assert module.Functor.id(D.dom) >> D is D
    with raises(AxiomError, match="composes with no functor"):
        DualRail() >> DualRail(colour="red")


EXACT = [
    "markov", "comarkov", "biproduct", "linear.markov", "linear.symmetric",
    "feedback.markov", "feedback.comarkov", "feedback.biproduct"]
OWN_WIRES = [
    "compact", "frobenius", "closed.markov", "closed.symmetric",
    "lambek.abstract", "peirce.beta", "peirce.formula", "dataflow.markov",
    "dataflow.symmetric", "feedback.closed.markov",
    "feedback.closed.symmetric"]


@mark.parametrize("name", EXACT + OWN_WIRES)
def test_to_braided_below(name):
    module = import_module(f"discopy.{name}")
    X, Y = map(module.Diagram.ob, "XY")
    image = module.Diagram.Swap(X, Y).to_braided()
    codomain = import_module(type(image).ar.__module__)
    assert isinstance(image, codomain.DualRailBraid)
    assert str(image) == "DualRailBraid(X @ X, Y @ Y)"
    if name in EXACT:
        x, y = (double_rail(codomain.Ty(name)) for name in "XY")
        assert image == codomain.DualRailBraid(x, y)


def test_to_braided_default_and_zero_width():
    from discopy import config

    X = Ty("X")
    twist = Diagram.twist(X)

    # width=None pulls the default width from discopy.config.
    assert twist.to_braided() == twist.to_braided(
        config.DRAWING_DEFAULT["ribbon_width"])

    # width=0 returns the diagram as is, i.e. without dual rails.
    assert twist.to_braided(width=0) == twist


def test_functor_twist_dagger():
    twist = Twist(Ty("X")).dagger()
    assert Functor(ob_map=lambda x: x, ar_map=lambda f: f)(twist) == twist


def test_to_hypergraph():
    # A twist is not the identity: it stays a box of the hypergraph and of
    # the map, where a symmetric category has no twist but the identity.
    from discopy import symmetric
    X, Y = map(Ty, "XY")
    for convert in (Diagram.to_hypergraph, Diagram.to_map):
        assert convert(Twist(X)).boxes == (Twist(X), )
        assert convert(Diagram.twist(X @ Y)).boxes == (
            Braid(X, Y), Twist(Y), Twist(X), Braid(Y, X))
    for representation in (Hypergraph, CMap):
        assert representation.twist(X).boxes == (Twist(X), )
    X = symmetric.Ty("X")
    assert symmetric.Hypergraph.twist(X) == symmetric.Hypergraph.id(X)
    assert symmetric.CMap.twist(X) == symmetric.CMap.id(X)


def test_Twist_to_tree():
    from discopy.utils import dumps, loads
    X = Ty("X")
    for twist in (Twist(X), Twist(X).dagger()):
        assert loads(dumps(twist)) == twist
        assert loads(dumps(twist)).is_dagger == twist.is_dagger


def test_dual_rail_to_tree():
    """#168: no dual rail diagram round-tripped, DualRailBraid and
    DualRailTwist falling through to cat.Box.from_tree."""
    from discopy.utils import dumps, loads
    X, Y = map(Ty, "XY")
    diagram = DualRail()(Braid(X, Y) >> Twist(Y) @ X)
    assert loads(dumps(diagram)) == diagram
    for box in (DualRailBraid(X @ X, Y @ Y), DualRailTwist(X @ X)):
        for term in (box, box.dagger()):
            assert loads(dumps(term)) == term
            assert loads(dumps(term)).is_dagger == term.is_dagger


def test_dual_rail_keeps_twist_dagger():
    X = Ty("X")
    twist = Twist(X)
    assert twist.dagger().to_braided().boxes[0].is_dagger
    assert twist.dagger().to_braided() == twist.to_braided().dagger()


def test_trace_to_braided():
    """B78 of #31: the dual rail of a trace is the trace of the doubled
    wires, a balanced diagram with no twist, at the symmetric level too."""
    from discopy.feedback import balanced, symmetric
    for module in (balanced, symmetric):
        Z = module.Ty("Z")
        g = module.Box("g", Z @ Z, Z @ Z)
        rails = balanced.Ty(*double_rail(Z @ Z).inside)
        image = g.trace().to_braided()
        assert isinstance(image, balanced.Diagram)
        assert image == balanced.Box("g", rails, rails).trace(n=2)


def test_dual_rail_delay():
    """The dual rail of a delay is the delay of the dual rail, its boxes
    being built from their arguments, as for twists and braids."""
    from discopy.feedback.balanced import Braid, Twist, Ty
    X, Y = map(Ty, "XY")
    for diagram in [Twist(X).dagger(), Braid(X, Y) >> Twist(Y) @ X]:
        assert diagram.delay().to_braided() == diagram.to_braided().delay()


def test_a_kappa_on_a_type_of_an_incomparable_level_raises():
    A = feedback.Ty("A")
    with raises(TypeError, match="feedback.Ty"):
        TermBase.generate(A, [1], [A], ["x"])
    t = TermBase.generate(Ty("A"), [1], [Ty("A")], ["x"])
    back = eval(str(t), TermBase.str_environment(t))
    assert type(back) is type(t) and back == t
