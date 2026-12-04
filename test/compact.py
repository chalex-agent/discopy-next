from pytest import raises

from discopy.compact import *


def test_Cup_Cap_dagger():
    n = Ty("n")
    assert Cap(n, n.l).dagger() == Cup(n, n.l)
    assert Cup(n, n.l).dagger() == Cap(n, n.l)


def test_Swap_is_a_ribbon_Braid():
    from discopy import ribbon
    from discopy.feedback.closed import balanced, symmetric
    x, y = Ty("x"), Ty("y")
    swap = Swap(x, y)
    assert isinstance(swap, ribbon.Braid)
    assert isinstance(symmetric.Swap(*map(symmetric.Ty, "xy")), balanced.Braid)
    assert (swap.left, swap.right, swap.dom, swap.cod) == (x, y, x @ y, y @ x)
    assert swap.dagger() == Swap(y, x) == Swap.from_tree(swap.dagger().to_tree())


def test_cup_chaining():
    n, s, p = map(Ty, "nsp")
    A = Box("A", Ty(), n @ p)
    V = Box("V", Ty(), n.r @ s @ n.l)
    B = Box("B", Ty(), p.r @ n)

    diagram = (A @ V @ B).cup(1, 5).cup(0, 1).cup(1, 2)
    expected_boxes = [
        A, V, B, Swap(p, n.r), Swap(p, s), Swap(p, n.l), Cup(p, p.r),
        Cup(n, n.r), Cup(n.l, n)]
    expected_offsets = [0, 2, 5, 1, 2, 3, 4, 0, 1]
    dom, boxes_and_offsets = Ty(), tuple(zip(expected_boxes, expected_offsets))
    expected_diagram = Diagram.decode(dom, boxes_and_offsets)
    assert diagram == expected_diagram

    with raises(ValueError):
        Id(n @ n.r).cup(0, 2)


def test_Permutation():
    x, y, z = map(Ty, "xyz")
    assert Diagram.Permutation is Permutation
    perm = Permutation(x @ y @ z, [2, 0, 1])
    assert isinstance(perm, Box) and perm.cod == z @ x @ y
    assert Equation(perm >> perm.dagger(), Id(x @ y @ z))
    assert isinstance(perm.inside[0], Layer)
    assert Box("f", x, y).inside[0].boxes_or_types == (Box("f", x, y), )
    assert type(perm.inside[0].boxes[0]) is Permutation
    assert Permutation(x @ y, [1, 0]) == Swap(x, y)
    assert issubclass(Swap, Permutation)
    assert Equation(perm, perm.to_swaps())

    perm = Permutation(x @ y @ z, [1, 0, 2])
    rotated = Permutation(perm.cod.r, [0, 2, 1])
    assert perm.l == perm.r == rotated
    assert perm.r.r == perm
    assert Equation(perm.r, perm.to_swaps().r)
    identity = Permutation(x @ y, [0, 1])
    assert identity.r.is_identity and isinstance(identity.r, Permutation)


def test_mixed_Layer_rotation_and_transpose():
    x, y, z = map(Ty, "xyz")
    permutation = Permutation(x @ y, [1, 0])
    f = Box("f", z, z)
    layer = Layer(permutation, f, Ty())
    assert layer.r.r == layer
    assert layer.r.boxes_or_types == (f.r, permutation.r)
    assert type(layer.r.boxes_or_types[-1]) is Swap
    diagram = Diagram((layer,), layer.dom, layer.cod)
    assert diagram.transpose_box(0, 0).boxes[-1] == f
    assert f.r in diagram.transpose_box(0, 1).boxes
    assert list(diagram.snake_removal()) == [diagram.to_staircases()]


def test_Sum():
    f = Box("f", "x", "x")
    assert Sum([f]) == f
    assert isinstance(f + f, Sum) and (f + f).terms == (f, f)
    image = Functor(lambda x: x, {f: f + f})(f)
    assert isinstance(image, Sum) and image.terms == (f, f)


def test_feedback_is_the_trace():
    x = Ty("x")
    f = Box("f", x @ x, x @ x)
    for traced in (f.feedback(), f.feedback(1), f.feedback(mem=x),
                   f.trace(), f.trace(1), f.trace(mem=x)):
        assert isinstance(traced, Diagram) and traced == f.trace()
    assert f.feedback(left=True) == f.trace(left=True)
    assert Equation(f.feedback(2), f.trace(2), f.trace(mem=x @ x))


def test_Ty_is_a_closed_symmetric_type():
    from discopy import closed
    assert isinstance(Ty("x"), closed.symmetric.Ty)
    assert isinstance(Diagram.id(Ty("x")), closed.symmetric.Diagram)


def test_Brauer_against_hypergraphs():
    import random
    rng = random.Random(0)
    x, y = Ty("x"), Ty("y")
    atoms = [x, x.r, y, y.r]

    def matching(dom, cod):
        points, wire = list(range(len(dom) + len(cod))), (dom @ cod).inside
        rng.shuffle(points)
        pairs = []
        while points:
            i = points.pop()
            j = next((j for j in points if (
                (i < len(dom)) == (j < len(dom))) != (wire[i] == wire[j])
                and (wire[i] == wire[j] or Ty(wire[i]).r == Ty(wire[j]))),
                None)
            if j is None:
                return None
            points.remove(j)
            pairs.append((i, j))
        return Brauer(dom, cod, pairs, rng.choices(atoms, k=rng.randint(0, 1)))

    found = equal = 0
    for _ in range(2000):
        dom = Ty().tensor(*rng.choices(atoms, k=rng.randint(0, 3)))
        cod = Ty().tensor(*rng.choices(atoms, k=rng.randint(0, 3)))
        left, right = matching(dom, cod), matching(dom, cod)
        if left is None or right is None:
            continue
        found, equal = found + 1, equal + (left == right)
        assert (left == right) == bool(Equation(
            left.to_generators(), right.to_generators()))
        assert Equation(left.to_generators(), left.to_generators().foliation())
        assert Functor.id(Diagram)(left)\
            == left.to_generators().merge_layers()
    assert found > 100 and equal > 10


def test_Brauer_whiskered_stays_Brauer():
    a = Ty("a")
    cup = Brauer(a @ a.r, Ty(), [(0, 1)])
    assert isinstance(a @ cup, Brauer) and isinstance(cup @ a, Brauer)
    f = Box("f", a @ a @ a.r, a)
    diagram = a @ Cap(a, a.r) >> a @ a @ Cap(a.r, a) @ a.r >> f @ a @ a.r
    assert Equation(diagram.foliation(), diagram)


def test_Brauer_and_TemperleyLieb_do_not_mix():
    from discopy import pivotal
    x, px = Ty("x"), pivotal.Ty("x")
    brauer = Brauer(x @ x.r, Ty(), [(0, 1)])
    matching = pivotal.TemperleyLieb(px @ px.r, pivotal.Ty(), [(0, 1)])
    for left, right in ((brauer, matching), (matching, brauer)):
        with raises(TypeError):
            left @ right


def test_self_dual_wire_str_reads_back():
    """ The string of a diagram on a self-dual wire reads back to it: the
    atom of the wire keeps its class, a daggered or delayed one is undone
    (next#901). """
    from discopy import frobenius
    x = Ty(frobenius.Wire('x'))
    d = Diagram.caps(x, x) >> Diagram.cups(x, x)
    assert Diagram.str_transparency(d)
    assert x.atoms() == [x]
