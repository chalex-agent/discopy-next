from math import inf, nan

from pytest import mark, raises

from discopy.abc import Rig, Ring
from discopy.scalar import (
    Boolean, Complex, Integer, Natural, Real, Tropical, Viterbi)


@mark.parametrize("scalar, is_ring", [
    (Boolean, False), (Natural, False), (Tropical, False), (Viterbi, False),
    (Integer, True), (Real, True), (Complex, True)])
def test_strongest_structure(scalar, is_ring):
    assert issubclass(scalar, Rig) and issubclass(scalar, Ring) == is_ring
    one, zero = scalar.id(), scalar.zero()
    assert one * zero == zero == zero * one and one + zero == one
    for x in (zero, one, *map(scalar, scalar.values)):
        assert eval(repr(x), {scalar.__name__: scalar}) == x


def test_tropical_shortest_path():
    # Paths a -> c: directly at cost 7, or through b at cost 2 + 3.
    ab, bc, ac = map(Tropical, (2, 3, 7))
    assert ab * bc + ac == Tropical(5)


@mark.parametrize("scalar, value", [
    (Boolean, 2), (Natural, -1), (Natural, .5), (Tropical, -inf),
    (Tropical, nan), (Viterbi, -1), (Viterbi, 2), (Viterbi, nan),
    (Integer, 1.5), (Integer, "a"), (Real, 1j), (Real, "a"), (Complex, "a")])
def test_values_outside_the_carrier_are_refused(scalar, value):
    with raises((ValueError, TypeError)):
        scalar(value)


def test_exponential_counts_labelled_structures_of_two_sorts():
    from itertools import count
    from math import factorial
    from discopy.scalar import Exponential, Polynomial, monomial
    x, y = map(Polynomial[Natural].variable, "xy")
    lists = Exponential[Natural](
        lambda: (x.constant(factorial(n)) * x ** n for n in count()))
    # One non-empty set on any a x-labels and b y-labels, a + b > 0.
    nonempty = Exponential[Natural](lambda: (sum(
        (x ** a * y ** (n - a) for a in range(n + 1)), x.zero())
        if n else x.zero() for n in count()))
    # Lists of non-empty sets are the ordered set partitions of the
    # a + b labels, counted by the Fubini numbers 3, 13 and 75.
    fubini = lists.substitute(x=nonempty)
    for a, b, expected in [(1, 1, 3), (2, 1, 13), (2, 2, 75)]:
        coefficients = dict(fubini.part(a + b).terms)
        assert coefficients[monomial(x=a, y=b)] == Natural(expected)


def test_series_substitution_refuses_a_constant_term():
    from discopy.scalar import Polynomial, Series
    x = Polynomial[Natural].variable("x")
    with raises(ValueError):
        Series[Natural].of(x).substitute(x=Series[Natural].id())


def test_finite_series_compare_exactly():
    from discopy.scalar import Polynomial, Series
    x = Polynomial[Natural].variable("x")
    left = Series[Natural].of(x) * Series[Natural].of(x + x.id())
    assert left == Series[Natural].of(x * x + x) != Series[Natural].of(x)
