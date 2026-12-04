from pytest import importorskip, raises

from discopy import matrix
from discopy.biproduct import *
from discopy.utils import AxiomError

X, Y = map(Ty, "XY")
f, g = Box("f", X, X), Box("g", X, X)


def test_Equation_counts_and_orders_paths():
    assert not Equation(Copy(X) >> Merge(X), Id(X))
    assert not Equation(Copy(X) >> f @ f >> Merge(X), f)
    assert Equation(Copy(X) >> f @ g >> Merge(X), Copy(X) >> g @ f >> Merge(X))
    assert not Equation(f >> g, g >> f)
    assert Equation(f + g + f, Copy(X, 3) >> f @ g @ f >> Merge(X, 3))
    assert Equation(Sum((), X, X), Discard(X) >> Noise(X))


def test_Equation_whatever_the_backend():
    importorskip("torch")
    with matrix.backend("pytorch"):
        assert Equation(Copy(X) >> f @ f >> Merge(X), f + f)
        assert not Equation(Copy(X) >> Merge(X), Id(X))


def test_Equation_reads_components():
    h = Box("h", X @ Y, X @ Y)
    left, right = X @ Noise(Y) >> h, Noise(X) @ Y >> h
    assert Equation(h, left @ right >> Diagram.merge(X @ Y))
    assert not Equation(h, left @ right >> Diagram.merge(X @ Y) >> h)
    assert not Equation(left >> X @ Discard(Y), Box("k", X, X))
    assert not Equation(Id(X), Id(Y))


def test_Matrix_errors():
    with raises(ValueError, match="2 rows of 1 entries"):
        Matrix(X @ X, X, [[1]])
    with raises(ValueError, match="natural number of paths"):
        Matrix(X, X, [[-1]])
    with raises(AxiomError, match="no path from Y to X"):
        Matrix(Y, X, [[1]])
    assert Matrix(Y, X, [[0]]) == (Discard(Y) >> Noise(X)).foliation()


def test_Matrix_plumbing():
    assert (X @ Copy(X)).inside[0].boxes_or_types == (
        Matrix(X @ X, X @ X @ X, [[1, 0, 0], [0, 1, 1]]), )
    assert Diagram.copy(X @ Y) == Matrix(
        X @ Y, X @ Y @ X @ Y, [[1, 0, 1, 0], [0, 1, 0, 1]])
    assert Diagram.noise(X @ Y) == Matrix(Ty(), X @ Y, [])
    assert Matrix(X @ Y, Ty(), [[], []]).dagger() == Diagram.noise(X @ Y)


def test_Functor_matrix():
    F = Functor({X: 2, Y: 1}, {f: [[1, 1], [0, 1]]}, cod=matrix.Matrix[int])
    plumbing = Matrix(X @ Y, Y @ X, [[0, 2], [3, 0]])
    assert F(plumbing) == matrix.Matrix[int](
        [[0, 2, 0], [0, 0, 2], [3, 0, 0]], 3, 3)
    assert F(Copy(X) >> f @ X >> Merge(X)) == matrix.Matrix[int](
        [[2, 1], [0, 2]], 2, 2)
    G = Functor({X: X @ Y, Y: Ty()}, {})
    assert G(plumbing) == Matrix(X @ Y, X @ Y, [[2, 0], [0, 2]])
    assert Functor({X: X, Y: Y}, {})(plumbing) == plumbing


def test_Functor_matrix_into_copies_and_merges():
    from discopy.hypergraph import Hypergraph
    H = Hypergraph[Diagram]
    assert Matrix(X, X @ X, [[1, 2]]).to_hypergraph()\
        == H.copy(X, 3) >> X @ H.merge(X)
    assert (Discard(X) >> Noise(X)).to_hypergraph()\
        == H.discard(X) >> H.noise(X)


def test_TermBase_reads_a_copy_as_wiring():
    """ A term that uses a variable twice evaluates to a copy, which reads
    back as wiring, so that the reading is the canonical form (next#938). """
    A = Ty("A")
    term = TermBase.generate(A, [1, 0, 0, 0, 1], [A], [None])
    assert str(term) == "A(lambda x0: c0(x0, x0))"
    assert TermBase.reading(term)
    h = Box("h", Y @ X @ X, X)
    assert str((Diagram.from_cofunction([1, 0, 0], X @ Y) >> h).to_term())\
        == "(X @ Y)(lambda x0, x1: h(x1, x0, x0))"
    assert "Merge(X)" in str((Merge(X) >> f).to_term())
