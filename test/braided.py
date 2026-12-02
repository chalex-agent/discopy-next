from discopy.braided import *
from pytest import raises
from discopy.utils import AxiomError


x, y, z = map(Ty, "xyz")
a, b = Ty('a'), Ty('b')
f = Box('f', a, b)

def test_hexagon():
    assert Diagram.braid(x, y @ z) == Braid(x, y) @ z >> y @ Braid(x, z)
    assert Diagram.braid(x @ y, z) == x @ Braid(y, z) >> Braid(x, z) @ y


def test_simplify():
    assert (Diagram.braid(x, y @ z) >> Diagram.braid(x, y @ z)[::-1]).simplify()\
        == Diagram.id(x @ y @ z)\
        == (Diagram.braid(y @ z, x)[::-1] >> Diagram.braid(y @ z, x)).simplify()


def test_simplify_foliated():
    g = Box('g', x, x)
    diagram = (f @ g >> Braid(b, x) >> Braid(b, x)[::-1]).foliation()
    assert len(diagram.inside[0].boxes) == 2
    assert diagram.simplify() == f @ x >> b @ g


def test_naturality_foliated():
    g = Box('g', z, z)
    diagram = g @ z @ f >> z @ Braid(z, b)
    assert diagram.foliation().naturality(1) == diagram.naturality(1)\
        == g @ Braid(z, a) >> z @ f @ z


def test_naturality_needs_a_braid():
    g, h = Box('g', x, y), Box('h', z @ y, y @ z)
    for diagram, i, down in [
            (z @ g >> h, 0, True),
            (z @ g >> Braid(y, z).dagger(), 0, True),
            (h[::-1] >> z @ g[::-1], 1, False),
            (z @ g, 0, False)]:
        with raises(AxiomError, match="no braid to slide"):
            diagram.naturality(i, down=down)


def test_to_hypergraph():
    # A braid is not a swap: it stays a box of the hypergraph and of the map.
    from discopy import hypergraph, cmap
    for convert in (Diagram.to_hypergraph, Diagram.to_map):
        assert convert(Braid(x, y)).boxes == (Braid(x, y), )
        assert convert(Diagram.braid(x @ y, z)).boxes == (
            Braid(y, z), Braid(x, z))
    for representation in (hypergraph.Hypergraph, cmap.CMap):
        assert representation[Diagram].braid(x, y).boxes == (Braid(x, y), )
        with raises(AxiomError, match="not symmetric"):
            representation[Diagram].swap(x, y)


def test_functor_factory():
    assert Diagram.functor_factory is Functor
    F = Diagram.functor_factory({x: y, y: x}, {})
    assert F(Braid(x, y)) == Braid(y, x)
    assert F(Braid(x, y).dagger()) == Braid(y, x).dagger()


def test_Braid_to_tree():
    from discopy.utils import dumps, loads
    for braid in (Braid(x, y), Braid(x, y).dagger()):
        assert loads(dumps(braid)) == braid
        assert loads(dumps(braid)).is_dagger == braid.is_dagger


def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)


def test_slide_needs_a_wire():
    from pytest import raises
    from discopy.utils import AxiomError
    f = Box('f', Ty('x'), Ty('x'))
    for left in (True, False):
        with raises(AxiomError):
            Slide.at(f, 0, left=left)


def test_BraidWord_against_the_Artin_action():
    def reduce(word):
        result = []
        for letter in word:
            if result and result[-1] == -letter:
                result.pop()
            else:
                result.append(letter)
        return tuple(result)

    def act(n, word):
        images = [(k, ) for k in range(1, n + 1)]
        for i in word:
            j = abs(i) - 1
            a, b = images[j], images[j + 1]
            inverse = lambda w: tuple(-c for c in w[::-1])
            images[j], images[j + 1] = (
                reduce(a + b + inverse(a)), a) if i > 0 else (
                b, reduce(inverse(b) + a + b))
        return tuple(images)

    import random
    rng = random.Random(0)
    for _ in range(500):
        n = rng.randint(2, 5)
        words = [[rng.choice([1, -1]) * rng.randint(1, n - 1)
                  for _ in range(rng.randint(0, 8))] for _ in range(2)]
        if rng.random() < .5:
            i = rng.randint(1, n - 1)
            words[1] = words[0] + ([i, i + 1, i, -i - 1, -i, -i - 1]
                                   if i < n - 1 else [i, -i])
        left, right = (BraidWord(x ** n, word) for word in words)
        assert (left == right) == (act(n, words[0]) == act(n, words[1]))
        assert act(n, left.word) == act(n, words[0])


def test_foliation_fuses_braids():
    braid = Braid(x, y)
    assert (braid >> braid[::-1]).foliation() == Id(x @ y)
    assert (braid @ z >> y @ Braid(x, z)).foliation()\
        == BraidWord(x @ y @ z, [1, 2])
    assert Functor.id(Diagram)(BraidWord(x @ y @ z, [1, 2]))\
        == BraidWord(x @ y @ z, [1, 2])
    assert Functor.id(Diagram)(BraidWord(x @ y @ z, [2])) == x @ Braid(y, z)


def test_feedback_layers_read_braid_words_as_plumbing():
    from discopy.feedback import balanced as fb
    from discopy.feedback.closed import balanced as fcb
    for module in (fb, fcb):
        x, y = module.Ty('x'), module.Ty('y')
        layer = module.Diagram.layer_factory
        assert layer.is_plumbing_box(module.BraidWord(x @ y, [1]))
        assert layer(module.BraidWord(x @ y, [1]), x)\
            == layer(module.BraidWord(x @ y @ x, [1]))
