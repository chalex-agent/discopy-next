# -*- coding: utf-8 -*-

from pytest import raises


def test_FinSet():
    from discopy.markov import Ty, Diagram, Functor
    from discopy.python import finset

    p = finset.Permutation.swap(2, 3)
    assert isinstance(p, finset.Cofunction)
    assert isinstance(p, finset.PROP)
    assert p == (3, 4, 0, 1, 2)
    assert p[-1] == 2
    assert p >> p.dagger() == finset.Permutation.id(5)
    assert p @ finset.Permutation((1, 0)) == (3, 4, 0, 1, 2, 6, 5)
    assert finset.Cofunction.swap(2, 3).inside == list(p.dagger())
    assert finset.Permutation((1, 0, 3, 2)).cycles() == ((0, 1), (2, 3))
    assert finset.Permutation.from_cycles([(0, 1), (2, 3)], 4)\
        == (1, 0, 3, 2)
    assert finset.Permutation((1, 0)).is_fixpoint_free_involution()
    assert finset.Permutation.is_swap([1, 0])
    assert not finset.Permutation.is_swap([0, 1])
    assert not finset.Cofunction([1, 0], 3, 2).is_swap()
    assert not finset.Permutation((0,)).is_fixpoint_free_involution()
    assert finset.Permutation.identity(2) == (0, 1)
    assert finset.Permutation((1, 0)).then((1, 0)) == (0, 1)
    assert finset.Permutation((1, 0, 2)).then((1, 2, 0)) == (2, 1, 0)
    assert finset.Permutation((1, 2, 0)).dagger() == (2, 0, 1)
    assert finset.Permutation((1, 0, 2)).rotate() == (0, 2, 1)
    assert finset.Permutation((1, 0, 2)).conjugate((2, 0, 1))\
        == (2, 1, 0)
    assert finset.Permutation((1, 2, 0)).cycle(1) == (1, 2, 0)
    assert finset.Permutation((1, 2, 0)).cycle(-1) == (2, 0, 1)
    assert finset.Permutation((1, 0, 3, 2)).coequalizer(
        finset.Permutation((0, 2, 1, 3))) == {0: 0, 1: 0, 2: 0, 3: 0}
    with raises(ValueError, match=r"permutation of range\(2\), got \(0, 0\)"):
        finset.Permutation((0, 0))
    with raises(ValueError):
        finset.Permutation((0,), size=2)
    with raises(ValueError):
        finset.Permutation.from_cycles([(0, 0)], 1)
    with raises(ValueError):
        finset.Permutation.from_cycles([(0, 2)], 2)
    with raises(ValueError):
        finset.Permutation.from_cycles([(0, 1), (1, 2)], 3)
    with raises(ValueError):
        finset.Permutation.from_transpositions([(0, 0)], 2)
    with raises(ValueError):
        finset.Permutation.from_transpositions([(0, 2)], 2)
    with raises(ValueError):
        finset.Permutation.from_transpositions([(0, 1), (1, 2)], 4)
    with raises(ValueError):
        finset.Permutation((0,)).cycle(1)
    function = finset.Cofunction([1, 0], 2, 2)
    permutation = finset.Permutation((1, 0))
    assert list(function) == [1, 0]
    assert function.index(0) == permutation.index(0) == 1
    assert function[-1] == permutation[-1] == 0
    with raises(IndexError):
        permutation[2]
    with raises(ValueError):
        permutation.index(2)
    assert finset.Cofunction({0: 1, 1: 0}, 2, 2) == function
    with raises(ValueError):
        finset.Cofunction([0], 1, 2)
    assert finset.Cofunction.permutation([1, 2, 0], [1, 1, 1]).inside\
        == [1, 2, 0]
    assert finset.Cofunction.permutation([0, 1], [1, 1])\
        == finset.Cofunction.id(2)
    assert permutation != [1, 0] and hash(permutation) == hash((1, 0))
    assert permutation.embed([2, 0], 3) == (2, 1, 0)

    x = Ty('x')
    copy, discard, swap = Diagram.copy(x), Diagram.copy(x, 0), Diagram.swap(x, x)
    F = Functor({x: 1}, {}, cod=finset.Cofunction)

    assert F(copy >> discard @ x) == F(Diagram.id(x)) == F(copy >> x @ discard)
    assert F(copy >> copy @ x) == F(Diagram.copy(x, 3)) == F(copy >> x @ copy)
    assert F(copy >> swap) == F(copy)


def test_gather():
    from discopy.python import finset

    assert finset.Permutation.gather([2, 0], 4, offset=1) == (1, 2, 0, 3)
    assert finset.Permutation.gather([1], 3, offset=2) == (0, 2, 1)
    assert finset.Permutation.gather([], 2) == (0, 1)
    with raises(ValueError):
        finset.Permutation.gather([0, 0], 2)
    with raises(ValueError):
        finset.Permutation.gather([1], 3, offset=3)


def test_Permutation_repr():
    from discopy import group, python  # noqa: F401, read by eval
    from discopy.python import finset

    p = finset.Permutation((2, 0, 1))
    assert repr(p) == "python.finset.Permutation((2, 0, 1))"
    assert str(p) == "(2, 0, 1)"
    assert type(eval(repr(p))) is finset.Permutation and eval(repr(p)) == p
    assert eval(repr(p)).dagger() == (1, 2, 0)
    assert p == (2, 0, 1) and hash(p) == hash((2, 0, 1))
    assert repr(group.Symmetric[3](p)) == "Symmetric[3]((2, 0, 1))"


def test_Function_swap_is_symmetric():
    from itertools import product
    from discopy.python.finset import Cofunction
    for x, y, z in product(range(4), repeat=3):
        assert Cofunction.swap(x, y + z) == (
            Cofunction.swap(x, y) @ Cofunction.id(z)
            >> Cofunction.id(y) @ Cofunction.swap(x, z))
        assert Cofunction.swap(x, y) >> Cofunction.swap(y, x)\
            == Cofunction.id(x + y)
    f, g = Cofunction([1, 0], 3, 2), Cofunction([0, 0], 1, 2)
    for a, b in [(f, g), (g, f)]:
        assert a @ b >> Cofunction.swap(a.cod, b.cod)\
            == Cofunction.swap(a.dom, b.dom) >> b @ a


def test_Function_permutation_moves_blocks():
    from discopy.python.finset import Cofunction, Permutation
    assert Cofunction.permutation([1, 0], [2, 3]) == Cofunction.swap(2, 3)
    assert Cofunction.permutation([2, 0, 1], [1, 2, 1])\
        == Cofunction([3, 0, 1, 2], 4, 4)
    assert Cofunction.permutation([1, 2, 0], [1, 1, 1])\
        == Cofunction(list(Permutation([1, 2, 0])), 3, 3)
    assert Cofunction.permutation([0, 1], [2, 3]) == Cofunction.id(5)


def test_Function_then_checks_composability():
    from discopy.utils import AxiomError
    from discopy.python.finset import Cofunction
    f, g, h = Cofunction([0, 1, 0], 2, 3), Cofunction([4, 0], 5, 2),\
        Cofunction([1, 0], 2, 2)
    for left, right in [(f, g), (f, h)]:
        with raises(AxiomError):
            left.then(right)
    with raises(AxiomError):
        h.then(h, f, h)
    assert h.then(h, h) == h


def test_Permutation_takes_only_bijections():
    from discopy.utils import AxiomError
    from discopy.python.finset import Cofunction, Permutation
    with raises(AxiomError):
        Permutation.id(2) >> Cofunction([1, 0], 3, 2)
    for function in [Cofunction([], 1, 0), Cofunction([0], 2, 1)]:
        with raises(ValueError):
            Permutation.id(1) @ function
    assert Permutation.id(2) >> Cofunction([1, 0], 2, 2) == (1, 0)
    assert Permutation.id(2).then(iter((1, 0))) == (1, 0)


def test_Function_says_what_is_wrong():
    from discopy.python.finset import Cofunction
    with raises(ValueError, match="function of length 2, got 1"):
        Cofunction([0], 1, 2)
    with raises(ValueError, match=r"function to range\(2\), got \[0, 2\]"):
        Cofunction([0, 2], 2, 2)


def test_counts_take_index():
    from discopy.abc import Nat
    from discopy.python.finset import Cospan, Cofunction
    assert Cofunction.copy(2, Nat(3)) == Cofunction.copy(2, 3)
    assert Cospan.spiders(Nat(2), Nat(1), 2) == Cospan.spiders(2, 1, 2)


def test_Cospan():
    from hypothesis import given
    from discopy.python.finset import Cospan
    with raises(ValueError):
        Cospan([], [], -1)

    @given(Cospan.strategy(dom=0, cod=0, max_size=0))
    def at_most_max_size(cospan):
        assert cospan == Cospan([], [], 0)
    at_most_max_size()


def test_Functor_into_Cospan_takes_its_dagger():
    """ rel-int/discopy-next#373: a cospan declares a dagger category, so a
    daggered box maps to the dagger of its image. """
    from discopy import monoidal
    from discopy.abc import DaggerCategory, Nat
    from discopy.python.finset import Cospan
    assert issubclass(Cospan, DaggerCategory)
    x = monoidal.Ty('x')
    f = monoidal.Box('f', x, x @ x)
    F = monoidal.Functor({x: Nat(1)}, {f: Cospan.copy(1)}, cod=Cospan)
    assert F(f.dagger()) == Cospan.copy(1).dagger() == Cospan.merge(1)
