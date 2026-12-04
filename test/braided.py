from discopy.braided import *
from pytest import raises
from discopy.utils import AxiomError


X, Y, Z = map(Ty, "XYZ")
A, B = map(Ty, "AB")
f = Box("f", A, B)

def test_hexagon():
    assert Diagram.braid(X, Y @ Z) == Braid(X, Y) @ Z >> Y @ Braid(X, Z)
    assert Diagram.braid(X @ Y, Z) == X @ Braid(Y, Z) >> Braid(X, Z) @ Y


def test_simplify():
    assert (Diagram.braid(X, Y @ Z) >> Diagram.braid(X, Y @ Z)[::-1]).simplify()\
        == Diagram.id(X @ Y @ Z)\
        == (Diagram.braid(Y @ Z, X)[::-1] >> Diagram.braid(Y @ Z, X)).simplify()


def test_simplify_foliated():
    g = Box("g", X, X)
    diagram = (f @ g >> Braid(B, X) >> Braid(B, X)[::-1]).foliation()
    assert len(diagram.inside[0].boxes) == 2
    assert diagram.simplify() == f @ X >> B @ g


def test_naturality_foliated():
    g = Box("g", Z, Z)
    diagram = g @ Z @ f >> Z @ Braid(Z, B)
    assert diagram.foliation().naturality(1) == diagram.naturality(1)\
        == g @ Braid(Z, A) >> Z @ f @ Z


def test_naturality_needs_a_braid():
    g, h = Box("g", X, Y), Box("h", Z @ Y, Y @ Z)
    for diagram, i, down in [
            (Z @ g >> h, 0, True),
            (Z @ g >> Braid(Y, Z).dagger(), 0, True),
            (h[::-1] >> Z @ g[::-1], 1, False),
            (Z @ g, 0, False)]:
        with raises(AxiomError, match="no braid to slide"):
            diagram.naturality(i, down=down)


def test_to_hypergraph():
    # A braid is not a swap: it stays a box of the hypergraph and of the map.
    from discopy import hypergraph, cmap
    for convert in (Diagram.to_hypergraph, Diagram.to_map):
        assert convert(Braid(X, Y)).boxes == (Braid(X, Y), )
        assert convert(Diagram.braid(X @ Y, Z)).boxes == (
            Braid(Y, Z), Braid(X, Z))
    for representation in (hypergraph.Hypergraph, cmap.CMap):
        assert representation[Diagram].braid(X, Y).boxes == (Braid(X, Y), )
        with raises(AxiomError, match="not symmetric"):
            representation[Diagram].swap(X, Y)


def test_functor_factory():
    assert Diagram.Functor is Functor
    F = Diagram.Functor({X: Y, Y: X}, {})
    assert F(Braid(X, Y)) == Braid(Y, X)
    assert F(Braid(X, Y).dagger()) == Braid(Y, X).dagger()


def test_Braid_to_tree():
    from discopy.utils import dumps, loads
    for braid in (Braid(X, Y), Braid(X, Y).dagger()):
        assert loads(dumps(braid)) == braid
        assert loads(dumps(braid)).is_dagger == braid.is_dagger


def test_slide_needs_a_wire():
    from pytest import raises
    from discopy.utils import AxiomError
    f = Box("f", Ty("X"), Ty("X"))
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
        left, right = (BraidWord(X ** n, word) for word in words)
        assert (left == right) == (act(n, words[0]) == act(n, words[1]))
        assert act(n, left.word) == act(n, words[0])


def test_foliation_fuses_braids():
    braid = Braid(X, Y)
    assert (braid >> braid[::-1]).foliation() == Id(X @ Y)
    assert (braid @ Z >> Y @ Braid(X, Z)).foliation()\
        == BraidWord(X @ Y @ Z, [1, 2])
    assert Functor.id(Diagram)(BraidWord(X @ Y @ Z, [1, 2]))\
        == BraidWord(X @ Y @ Z, [1, 2])
    assert Functor.id(Diagram)(BraidWord(X @ Y @ Z, [2])) == X @ Braid(Y, Z)


def test_feedback_layers_read_braid_words_as_plumbing():
    from discopy.feedback import balanced as fb
    from discopy.feedback.closed import balanced as fcb
    for module in (fb, fcb):
        X, Y = module.Ty("X"), module.Ty("Y")
        layer = module.Diagram.Layer
        assert layer.is_plumbing_box(module.BraidWord(X @ Y, [1]))
        assert layer(module.BraidWord(X @ Y, [1]), X)\
            == layer(module.BraidWord(X @ Y @ X, [1]))
