from pytest import importorskip, raises

from discopy import messages
from discopy import monoidal
from discopy.monoidal import Colour
from discopy.rigid import *


def test_Ob_init():
    with raises(TypeError) as err:
        Wire("x", z="y")


def test_Ob_eq():
    assert Wire("a") == Wire("a").l.r and Wire("a") != "a"


def test_Ob_hash():
    a = Wire("a")
    assert {a: 42}[a] == 42


def test_Ty_over_under():
    x, y = Ty("x"), Ty("y")
    assert x.over(y) == x @ y.l == x << y
    assert y.under(x) == x.r @ y == x >> y


def test_Box_hash():
    x, y = Ty("x"), Ty("y")
    f = Box("f", x, y)
    assert f == f @ Id()
    assert hash(f) == hash(f @ Id())
    assert hash(f) == hash(Id() @ f)
    assert f @ Id() in {f}
    assert {f: 42}[f @ Id()] == 42


def test_Box_hash_winding():
    """
    Rigid boxes that differ only by their winding number must not be equal
    nor hash equally, see https://github.com/discopy/discopy/pull/387
    """
    x = Ty("x")
    f = Box("f", x, x)
    assert f != f.rotate() and hash(f) != hash(f.rotate())
    assert f == Box("f", x, x) and hash(f) == hash(Box("f", x, x))


def test_Box_dagger_keeps_winding():
    from discopy import rigid
    x, y = Ty("x"), Ty("y")
    f = Box("f", x, y)
    for box in [f.r, f.l, f.r.r, f.l.l]:
        assert box[::-1].z == box.z and box[::-1][::-1] == box
        assert eval(repr(box[::-1])) == box[::-1]
    assert f.r[::-1] == f[::-1].r and f.l[::-1] == f[::-1].l


def test_Ob_repr():
    assert repr(Wire("a", z=42)) == "rigid.Wire('a', z=42)"


def test_Ob_str():
    a = Wire("a")
    assert str(a) == "a" and str(a.r) == "a.r" and str(a.l) == "a.l"


def test_Wire_unwind():
    red, blue = Colour("red"), Colour("blue")
    x = Wire("x", dom=red, cod=blue)
    assert x.r.r.unwind() == x


def test_the_empty_type_of_a_colour_is_its_own_adjoint():
    """ The empty type of a colour carries it on both sides, so taking an
    adjoint swaps it for itself: ``t.r.l == t`` down the hierarchy, and the
    colour survives the round trip through ``repr``, see #636. """
    from discopy import frobenius, pivotal, rigid
    black = Colour("black")
    for module in (rigid, pivotal, frobenius):
        unit = module.Ty.id(black)
        assert unit.l == unit == unit.r
        assert unit.r.dom == unit.r.cod == black
        assert eval(repr(unit), {
            module.__name__.split(".")[-1]: module,
            "monoidal": monoidal}) == unit
    assert Ty.id(black) != Ty() and Ty.id(black).r != Ty()


def test_Ty_z():
    with raises(ValueError):
        Ty("x", "y").z
    with raises(ValueError):
        Ty().z
    assert Ty("x").l.z == -1


def test_Nat_r():
    assert Nat(2).r == Nat(2)


def test_Diagram_cups():
    with raises(TypeError) as err:
        Diagram.cups("x", Ty("x"))
    with raises(TypeError) as err:
        Diagram.cups(Ty("x"), "x")


def test_Diagram_caps():
    with raises(TypeError) as err:
        Diagram.caps("x", Ty("x"))
    with raises(TypeError) as err:
        Diagram.caps(Ty("x"), "x")


def test_Diagram_cups_caps_of_unequal_lengths():
    x = Ty("x")
    for left, right in [(Ty(), x.r), (x, Ty()), (x @ x, x.r)]:
        with raises(AxiomError):
            Diagram.cups(left, right)
        with raises(AxiomError):
            Diagram.caps(right, left)


def test_Diagram_normal_form():
    x = Ty("x")
    assert Id(x).transpose(left=True).normal_form() == Id(x.l)
    assert Id(x).transpose().normal_form() == Id(x.r)

    f = Box("f", Ty("a"), Ty("b") @ Ty("c"))
    assert f.normal_form() == f
    assert f.transpose().transpose(left=True).normal_form() == f
    assert f.transpose(left=True).transpose().normal_form() == f
    diagram = f\
        .transpose(left=True).transpose(left=True).transpose().transpose()
    assert diagram.normal_form() == f
    snake = x @ Cap(x.r, x) >> Cup(x, x.r) @ x
    assert (f @ snake).foliation().normal_form() == f @ x

    Eckmann_Hilton = Box("s0", Ty(), Ty()) @ Box("s1", Ty(), Ty())
    with raises(NotImplementedError) as err:
        Eckmann_Hilton.normal_form()
    assert str(err.value) == messages.NOT_CONNECTED.format(Eckmann_Hilton)


def test_Cup_init():
    with raises(TypeError):
        Cup("x", Ty("y"))
    with raises(TypeError):
        Cup(Ty("x"), "y")
    t = Ty("n", "s")
    with raises(ValueError) as err:
        Cup(t, t.r)
    with raises(ValueError) as err:
        Cup(Ty(), Ty())


def test_Cap_init():
    with raises(TypeError):
        Cap("x", Ty("y"))
    with raises(TypeError):
        Cap(Ty("x"), "y")
    t = Ty("n", "s")
    with raises(ValueError) as err:
        Cap(t, t.l)
    with raises(ValueError) as err:
        Cap(Ty(), Ty())


def test_Cup_Cap_adjoint():
    n = Ty("n")
    assert Cap(n, n.l).l == Cup(n.l.l, n.l)
    assert Cap(n, n.l).r == Cup(n, n.r)
    assert Cup(n, n.r).l == Cap(n, n.l)
    assert Cup(n, n.r).r == Cap(n.r.r, n.r)


def test_AxiomError():
    n, s = Ty("n"), Ty("s")
    with raises(AxiomError) as err:
        Cup(n, n)
    with raises(AxiomError) as err:
        Cup(n, s)
    with raises(AxiomError) as err:
        Cup(n, n.l)
    with raises(AxiomError) as err:
        Cup(n, n.r).dagger()
    with raises(AxiomError) as err:
        Cap(n, n.l).dagger()
    with raises(AxiomError) as err:
        Cup(n, n.l.l)
    with raises(AxiomError) as err:
        Cap(n, n.l.l)


def test_id_adjoint():
    assert Id(Ty("n")).r == Id(Ty("n").r)
    assert Id(Ty("n")).l == Id(Ty("n").l)
    assert Id().l == Id() == Id().r


def test_sum_adjoint():
    x = Ty("x")
    two, boxes = Box("two", x, x), Box("boxes", x, x)
    two_boxes = two + boxes
    assert two_boxes.l == two.l + boxes.l
    assert two_boxes.l.r == two_boxes


def test_curry_uncurry():
    x, y, z = map(Ty, "xyz")
    f = Box("f", x @ y, z)
    assert f.curry(n=0) == f == f.uncurry(n=0)
    assert f.curry().uncurry().normal_form() == f
    assert f.curry(left=False).uncurry(left=False).normal_form() == f
    assert f.curry(n=2).uncurry(n=2).normal_form() == f
    with raises(ValueError):
        f.curry(n=3)
    with raises(ValueError):
        f.uncurry(n=2)


def test_curry_zero():
    x = Ty("x")
    f = Box("f", x @ x, x)
    assert f.curry(0) == f == f.curry(0, left=False)


def test_functor_factory():
    """ The functor of a rigid diagram rotates, so a boundary keeps its z. """
    x, y = Ty("x"), Ty("y")
    assert Diagram.functor_factory is Functor
    assert Diagram.functor_factory({x: y}, {})(x.r) == y.r


def test_to_rigid_is_the_identity_on_rigid_diagrams():
    x, y = Ty("x"), Ty("y")
    f, g = Box("f", x, y, data=7), Box("g", x.r, y)
    for diagram in (g, f.r, f.l, Cup(x, x.r) >> Cap(y, y.l)):
        assert diagram.to_rigid() == diagram
    assert f.l.to_rigid().data == 7


def test_Layer_merge_to_identity():
    x = Ty("x")
    with raises(AxiomError):  # a snake is no layer, see #599.
        Layer(Cap(x, x.l), x).merge(Layer(x, Cup(x.l, x)))


def test_rotated_box_serialisation():
    from hypothesis import find, given, settings
    from discopy.utils import dumps, loads
    for z in [-2, -1, 1, 2]:
        assert find(Box.strategy(), lambda box, z=z: box.z == z).z == z

    from discopy import pivotal
    f = pivotal.Box("f", pivotal.Ty("x"), pivotal.Ty("y"))
    for box in [f.r.delay(), f.delay().l.l]:
        assert loads(dumps(box)) == box

    @settings(max_examples=50)
    @given(Box.strategy())
    def round_trip(box):
        assert loads(dumps(box)) == box
    round_trip()


def test_Bubble_rotate():
    from discopy import rigid
    from discopy.utils import dumps, loads
    x, y = Ty("x"), Ty("y")
    f, g = Box("f", x, y), Box("g", y, x)
    bubble = f.bubble(name="N")
    assert (bubble.r.dom, bubble.r.cod, bubble.r.z) == (y.r, x.r, 1)
    assert bubble.r.args == (f, ) and bubble.r != f.r.bubble(name="N")
    assert bubble.r.l == bubble == bubble.l.r and bubble.r.r != bubble
    for rotated in (bubble.r, bubble.l.l):
        assert eval(repr(rotated)) == rotated == loads(dumps(rotated))
        assert rotated[::-1][::-1] == rotated
        assert eval(repr(rotated[::-1])).is_dagger
    assert str(bubble.l.l) == "(f).bubble(name='N').l.l"
    assert bubble.r[::-1] == bubble[::-1].r
    F = Functor({x: y, y: x}, {f: g})
    assert F(bubble.r) == F(bubble).r == g.bubble(name="N").r


def test_Bubble_rotate_subs():
    importorskip("sympy")
    from sympy.abc import phi
    x, y = Ty("x"), Ty("y")
    symbolic = Box("f", x, y, data=phi).bubble()
    assert symbolic.r.subs(phi, 1) == symbolic.subs(phi, 1).r


def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)


def test_str_transparency_of_a_rotated_box():
    """ A rotated box prints as its unwound box rotated, e.g. ``f.r``, so
    its atom is that box, by its name, see #489. """
    x, y = Ty("x"), Ty("y")
    f = Box("f", x, y)
    for box in [f.r, f.l, f.r.r, f.l.l, f[::-1].r, f.l[::-1].l]:
        assert box.atoms()[0] == f
        assert Diagram.str_transparency(box)
    assert Diagram.str_transparency(f.l @ f.r >> x.l @ f.r[::-1])


def test_normalization_yanks_snakes():
    n = Ty("n")
    f = Box("f", n, n)
    snake = n @ Cap(n.r, n) >> Cup(n, n.r) @ n
    rewrite = (f @ snake).foliation().normalization()
    assert type(rewrite) is Diagram.rewrite_factory
    assert rewrite.cod == f @ n == (f @ snake).foliation().normal_form()


def test_rotations_of_a_box_with_args_keep_its_drawing_name():
    from discopy import rigid
    x = rigid.Ty("x")
    W = rigid.Box("f", x, x).bubble(drawing_name="W")
    for box in (W.r, W.l, W.r.l, W.l.r, W.r[::-1]):
        assert box.drawing_name == "W"


def test_rotations_of_a_box_with_args_turn_its_args():
    from discopy import rigid
    x, y = rigid.Ty("x"), rigid.Ty("y")
    f, g = rigid.Box("f", x, y), rigid.Box("g", y, x)

    def W(dom, cod, *args):
        return rigid.Box("W", dom, cod, args=args, drawing_name="W")
    # Drawn as the half turn of its picture: its args turned, in reverse.
    for turned, args in [(W(x, y, f, g).r, (g.r, f.r)),
                         (W(x, y, f, g).l, (g.l, f.l)),
                         (W(x, y, f, g).r.r, (f.r.r, g.r.r))]:
        assert turned.args == (f, g)
        assert turned.to_drawing() == W(turned.dom, turned.cod, *args)\
            .to_drawing()
    # An arg that cannot turn, e.g. a monoidal box, is drawn as it is.
    from discopy import monoidal
    arg = monoidal.Box("f", "x", "x")
    turned = W(x, x, arg).r
    assert turned.to_drawing() == W(turned.dom, turned.cod, arg).to_drawing()
