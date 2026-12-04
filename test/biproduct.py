from pytest import importorskip, raises

from discopy import matrix
from discopy.biproduct import *
from discopy.utils import AxiomError

x, y = Ty("x"), Ty("y")
f, g = Box("f", x, x), Box("g", x, x)


def test_Equation_counts_and_orders_paths():
    assert not Equation(Copy(x) >> Merge(x), Id(x))
    assert not Equation(Copy(x) >> f @ f >> Merge(x), f)
    assert Equation(Copy(x) >> f @ g >> Merge(x), Copy(x) >> g @ f >> Merge(x))
    assert not Equation(f >> g, g >> f)
    assert Equation(f + g + f, Copy(x, 3) >> f @ g @ f >> Merge(x, 3))
    assert Equation(Sum((), x, x), Discard(x) >> Noise(x))


def test_Equation_whatever_the_backend():
    importorskip("torch")
    with matrix.backend("pytorch"):
        assert Equation(Copy(x) >> f @ f >> Merge(x), f + f)
        assert not Equation(Copy(x) >> Merge(x), Id(x))


def test_Equation_reads_components():
    h = Box("h", x @ y, x @ y)
    left, right = x @ Noise(y) >> h, Noise(x) @ y >> h
    assert Equation(h, left @ right >> Diagram.merge(x @ y))
    assert not Equation(h, left @ right >> Diagram.merge(x @ y) >> h)
    assert not Equation(left >> x @ Discard(y), Box("k", x, x))
    assert not Equation(Id(x), Id(y))


def test_Matrix_errors():
    with raises(ValueError, match="2 rows of 1 entries"):
        Matrix(x @ x, x, [[1]])
    with raises(ValueError, match="natural number of paths"):
        Matrix(x, x, [[-1]])
    with raises(AxiomError, match="no path from y to x"):
        Matrix(y, x, [[1]])
    assert Matrix(y, x, [[0]]) == (Discard(y) >> Noise(x)).foliation()


def test_Matrix_plumbing():
    assert (x @ Copy(x)).inside[0].boxes_or_types == (
        Matrix(x @ x, x @ x @ x, [[1, 0, 0], [0, 1, 1]]), )
    assert Diagram.copy(x @ y) == Matrix(
        x @ y, x @ y @ x @ y, [[1, 0, 1, 0], [0, 1, 0, 1]])
    assert Diagram.noise(x @ y) == Matrix(Ty(), x @ y, [])
    assert Matrix(x @ y, Ty(), [[], []]).dagger() == Diagram.noise(x @ y)


def test_Functor_matrix():
    F = Functor({x: 2, y: 1}, {f: [[1, 1], [0, 1]]}, cod=matrix.Matrix[int])
    plumbing = Matrix(x @ y, y @ x, [[0, 2], [3, 0]])
    assert F(plumbing) == matrix.Matrix[int](
        [[0, 2, 0], [0, 0, 2], [3, 0, 0]], 3, 3)
    assert F(Copy(x) >> f @ x >> Merge(x)) == matrix.Matrix[int](
        [[2, 1], [0, 2]], 2, 2)
    G = Functor({x: x @ y, y: Ty()}, {})
    assert G(plumbing) == Matrix(x @ y, x @ y, [[2, 0], [0, 2]])
    assert Functor({x: x, y: y}, {})(plumbing) == plumbing


def test_Functor_matrix_into_copies_and_merges():
    from discopy.hypergraph import Hypergraph
    H = Hypergraph[Diagram]
    assert Matrix(x, x @ x, [[1, 2]]).to_hypergraph()\
        == H.copy(x, 3) >> x @ H.merge(x)
    assert (Discard(x) >> Noise(x)).to_hypergraph()\
        == H.discard(x) >> H.noise(x)


def test_TermBase_reads_a_copy_as_wiring():
    """ A term that uses a variable twice evaluates to a copy, which reads
    back as wiring, so that the reading is the canonical form (next#938). """
    a = Ty('a')
    term = TermBase.generate(a, [1, 0, 0, 0, 1], [a], [None])
    assert str(term) == "a(lambda x0: c0(x0, x0))"
    assert TermBase.reading(term)
    h = Box('h', y @ x @ x, x)
    assert str((Diagram.from_cofunction([1, 0, 0], x @ y) >> h).to_term())\
        == "(x @ y)(lambda x0, x1: h(x1, x0, x0))"
    assert "Merge(x)" in str((Merge(x) >> f).to_term())
