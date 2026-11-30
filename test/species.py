import math
import random

import pytest
from hypothesis import find, given, settings

from discopy.species import Atom, Product, Ref, Sum, System, trees

T = Ref("T")
BINARY = System(T=Atom("leaf") + Atom("node") * T * T)


def size(structure) -> int:
    if isinstance(structure, str):
        return 1
    return sum(map(size, structure))


def test_terms():
    leaf, node = Atom("leaf"), Atom("node")
    assert leaf + node * T == Sum(leaf, Product(node, T))
    assert (leaf + node) + T == leaf + (node + T)
    assert (leaf * node) * T == leaf * (node * T)
    assert str(Sum()) == "0" and str(Product()) == "1"
    assert (leaf + node * T).refs == {"T"} and not leaf.refs


def test_value():
    """ The generating function of binary trees, in closed form. """
    z = .2
    value = BINARY.value({"leaf": z, "node": 1})["T"]
    assert value == pytest.approx((1 - math.sqrt(1 - 4 * z)) / 2)
    with pytest.raises(ArithmeticError):
        BINARY.value({"leaf": .3, "node": 1})


def test_sample():
    """ The mean size of a draw is that of the generating function. """
    weights, rng = {"leaf": .2, "node": 1}, random.Random(0)

    def choose(shares):
        return rng.choices(range(len(shares)), shares)[0]

    means = BINARY.means("T", weights)
    draws = [BINARY.sample("T", weights, choose) for _ in range(4000)]
    assert sum(map(size, draws)) / len(draws) == pytest.approx(
        means["leaf"] + means["node"], rel=.05)


def test_cap():
    """ Past the cap, a sum chooses only what ends the structure. """
    def last(shares):
        return max(i for i, share in enumerate(shares) if share)
    assert size(BINARY.sample("T", {"leaf": .2, "node": 1}, last, cap=8)) < 30


@pytest.mark.parametrize("arities", [
    {"ax": 0, "cut": 2},
    {"ax": 0, "braid": 0, "cut": 2, "mix": 2, "trace": 1},
])
def test_trees(arities):
    """ The closed form meets its targets, every node with a share. """
    system, weights = trees(arities, leaves=1.5, nodes=4.)
    means = system.means("T", weights)
    assert means["leaf"] == pytest.approx(1.5, rel=1e-4)
    assert sum(means[name] for name in arities) == pytest.approx(4., rel=1e-4)
    assert min(means.values()) > .1


def test_trees_out_of_reach():
    """ With no binary node, a tree has one leaf: the size moves. """
    system, weights = trees({"ax": 0, "form": 1}, leaves=1.5, nodes=4.)
    assert system.means("T", weights)["leaf"] < 1


def test_strategy():
    system, weights = trees({"ax": 0, "cut": 2}, leaves=1.5, nodes=2.)
    strategy = system.strategy("T", weights)
    assert find(strategy, lambda _: True) == "leaf"
    assert find(strategy, lambda s: s[0] == "cut") == ("cut", "leaf", "leaf")

    @settings(max_examples=50)
    @given(strategy)
    def bounded(shape):
        assert size(shape) < 200
    bounded()
