from math import factorial

from pytest import mark, raises

from discopy.scalar import Natural
from discopy.species import Monomial, Species, Ty

x, y = Ty("x"), Ty("y")
sets = Species.lazy(
    x, x, lambda n: ({Monomial.symmetric(n): 1} if n else {}, ))
lists = Species.lazy(x, x, lambda n: ({Monomial((n, )): 1} if n else {}, ))
cycles = Species.lazy(x, x, lambda n: ({Monomial(
    (n, ), [tuple((i + 1) % n for i in range(n))]): 1} if n else {}, ))


def labelled(f, n):
    return dict(f.count()[0].part(n).terms)[(("x", n), )]


@mark.parametrize("f, expected", [
    (cycles >> sets, [1, 2, 6, 24, 120]),    # permutations
    (sets >> sets, [1, 2, 5, 15, 52]),       # set partitions, Bell
    (sets >> lists, [1, 3, 13, 75, 541]),    # ordered set partitions
])
def test_substitution_counts_labelled_structures(f, expected):
    assert [labelled(f, n) for n in range(1, 6)]\
        == list(map(Natural, expected))


def test_substitution_keeps_symmetries():
    # Sets of non-empty sets on three labels, unlabelled: {abc}, {a}{bc},
    # {a}{b}{c}, i.e. three orbits, with groups S3, S1 x S2 and S3.
    part = dict((sets >> sets).part(3)[0])
    assert sorted(m.order for m in part) == [2, 6]
    assert part[Monomial.symmetric(3)] == 2


def test_evaluate_counts_orbits():
    # Multisets of size two on three labels are six, lists nine, cyclic
    # words of length three on two letters four.
    pairs = Species.of(x, x, {Monomial.symmetric(2): 1})
    necklaces = Species.of(x, x, {Monomial((3, ), [(1, 2, 0)]): 1})
    assert len(pairs.evaluate("abc")[0]) == 6
    assert len(necklaces.evaluate("ab")[0]) == 4
    assert len(Species.of(x, x, {Monomial((2, )): 1}).evaluate("abc")[0]) == 9


def test_two_sorts_and_cartesian_structure():
    f = Species.of(x @ x, x, {Monomial((1, 1)): 1})
    pair = Species.copy(x) >> f
    assert pair == Species.of(x, x, {Monomial((2, )): 1})
    assert Species.copy(x) >> Species.discard(x) @ x == Species.id(x)


def test_conjugate_groups_give_equal_monomials():
    assert Monomial((3, ), [(1, 0, 2)]) == Monomial((3, ), [(0, 2, 1)])
    with raises(ValueError):
        Monomial((1, 1), [(1, 0)])


def test_finite_species_read_back():
    f = Species.of(x @ y, x @ y, {Monomial((1, 1), [(0, 1)][:0]): 2}, {})
    assert eval(repr(f), {"Species": Species, "Monomial": Monomial,
                          "monoidal": __import__("discopy.monoidal")
                          .monoidal}) == f


def test_constant_into_infinite_is_refused():
    one = Species.of(x, x, {Monomial((0, )): 1})
    with raises(ValueError):
        one >> lists


def test_derivative_of_cycles_is_lists():
    assert all(dict(cycles.derivative(0).part(n)[0])
               == {Monomial((n, )): 1} for n in range(5))
    assert factorial(3) == labelled(lists, 3).value
