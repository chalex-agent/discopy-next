from collections import Counter

from hypothesis import given, strategies as st
from pytest import raises

from discopy.monoidal import Ty
from discopy.polynomial import Datatype, Monomial, Polynomial, chain

monomials = st.builds(
    Monomial, st.lists(st.sampled_from("AB"), max_size=2).map(
        lambda names: Ty(*names)), st.integers(0, 2))
polynomials = st.lists(monomials, max_size=2).map(
    lambda ms: Polynomial(*ms))


def up_to_symmetry(polynomial):
    """ The monomials as a multiset, each coefficient as a multiset. """
    return Counter(
        (tuple(sorted(map(str, m.coefficient.inside))), m.exponent)
        for m in polynomial.monomials)


@given(polynomials, polynomials)
def test_product_rule(f, g):
    assert up_to_symmetry((f @ g).derivative()) == up_to_symmetry(
        f.derivative() @ g | f @ g.derivative())


@given(polynomials, polynomials)
def test_chain_rule(f, g):
    assert up_to_symmetry(f.compose(g).derivative()) == up_to_symmetry(
        f.derivative().compose(g) @ g.derivative())


@given(polynomials, polynomials, polynomials)
def test_compose_associativity(f, g, h):
    assert up_to_symmetry(f.compose(g).compose(h))\
        == up_to_symmetry(f.compose(g.compose(h)))


def test_substitute_is_term():
    A, S = Ty('A'), Ty('S')
    tree = Datatype.tree(A, S)
    leaf, node = tree.constructors
    two = ("Node", ("Leaf", ), ("Leaf", ))
    assert tree.substitute(node, tree.term(two), leaf)\
        == tree.term(("Node", two, ("Leaf", )))
    with raises(ValueError):
        tree.substitute(node, leaf)
    with raises(ValueError):
        Datatype.list(A, S).term(chain(-1))


@given(polynomials)
def test_repr_is_transparent(f):
    from discopy import monoidal
    assert eval(repr(f), dict(
        Polynomial=Polynomial, Monomial=Monomial, monoidal=monoidal)) == f


def test_what_is_refused():
    X, S = Polynomial.variable(), Ty('S')
    with raises(ValueError, match="exponent"):
        X ** -1
    with raises(ValueError, match="carrier"):
        Datatype(Polynomial.constant(S) | X, S, "Zero", "Succ")
