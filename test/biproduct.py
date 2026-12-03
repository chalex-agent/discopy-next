from pytest import importorskip, raises

from discopy import matrix
from discopy.biproduct import (
    Box, Copy, Diagram, Discard, Equation, Functor, Id, Matrix, Merge, Noise,
    Paths, Sum, Ty)
from discopy.utils import AxiomError

x, y = Ty('x'), Ty('y')
f, g = Box('f', x, x), Box('g', x, x)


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
    h = Box('h', x @ y, x @ y)
    left, right = x @ Noise(y) >> h, Noise(x) @ y >> h
    assert Equation(h, left @ right >> Diagram.merge(x @ y))
    assert not Equation(h, left @ right >> Diagram.merge(x @ y) >> h)
    assert not Equation(left >> x @ Discard(y), Box('k', x, x))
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


def test_Functor_non_biproduct_codomains():
    from discopy import comarkov, feedback, frobenius, markov, symmetric
    plumbing = Matrix(x @ y, y @ x, [[0, 2], [3, 0]])
    for diagram in (
            Copy(x), Merge(x), Discard(x), Noise(x),
            Matrix(x, x, [[2]]), Matrix(x, x, [[0]]), plumbing):
        mapped = diagram.to_map()
        assert (mapped.dom, mapped.cod) == (diagram.dom, diagram.cod)
    assert Copy(x).to_hypergraph().dom == x
    assert Matrix(x, x, [[2]]).to_hypergraph().dom == x

    fx, fy = frobenius.Ty('x'), frobenius.Ty('y')
    F = Functor({x: fx, y: fy}, {}, cod=frobenius.Diagram)
    assert F(Copy(x)) == frobenius.Spider(1, 2, fx)
    assert F(Merge(x)) == frobenius.Spider(2, 1, fx)
    assert F(Discard(x)) == frobenius.Spider(1, 0, fx)
    assert F(Noise(x)) == frobenius.Spider(0, 1, fx)
    assert F(Matrix(x, x, [[2]]))\
        == frobenius.Spider(1, 2, fx) >> frobenius.Spider(2, 1, fx)
    assert F(Matrix(x, x, [[0]]))\
        == frobenius.Spider(1, 0, fx) >> frobenius.Spider(0, 1, fx)
    assert (F(plumbing).dom, F(plumbing).cod) == (fx @ fy, fy @ fx)
    wide = Functor({x: fx @ fy}, {}, cod=frobenius.Diagram)(
        Matrix(x, x, [[2]]))
    assert (wide.dom, wide.cod) == (fx @ fy, fx @ fy)

    mx = markov.Ty('x')
    Fm = Functor({x: mx}, {}, cod=markov.Diagram)
    assert Fm(Copy(x)) == markov.Copy(mx)
    assert Fm(Discard(x)) == markov.Discard(mx)

    cx = comarkov.Ty('x')
    Fc = Functor({x: cx}, {}, cod=comarkov.Diagram)
    assert Fc(Merge(x)) == comarkov.Merge(cx)
    assert Fc(Noise(x)) == comarkov.Noise(cx)

    sx = symmetric.Ty('x')
    c_box = symmetric.Box('c', sx, sx @ sx)
    Fs = Functor({x: sx}, {Copy(x): c_box}, cod=symmetric.Diagram)
    assert Fs(Copy(x)) == c_box

    assert (f >> Matrix(x, x, [[2]])).to_drawing().dom == f.dom.to_drawing()

    fbp = feedback.biproduct
    vx = fbp.Ty('x')
    for diagram in (
            fbp.Copy(vx), fbp.Merge(vx), fbp.Discard(vx), fbp.Noise(vx),
            fbp.Matrix(vx, vx, [[2]])):
        mapped = diagram.to_map()
        assert (mapped.dom, mapped.cod) == (diagram.dom, diagram.cod)
    Ff = fbp.Functor({vx: fx}, {}, cod=frobenius.Diagram)
    assert Ff(fbp.Matrix(vx, vx, [[2]]))\
        == frobenius.Spider(1, 2, fx) >> frobenius.Spider(2, 1, fx)


def test_Paths_cast_equality_and_arithmetic():
    assert Paths.cast(0) == Paths() == 0
    assert Paths.cast(2) == Paths({(): 2}) == 2
    for invalid in (None, "", [], "foo", True, False, 1.5):
        with raises(TypeError):
            Paths.cast(invalid)
        assert Paths() != invalid and invalid != Paths()
        assert Paths({(): 1}) != invalid and invalid != Paths({(): 1})
        assert Paths.__eq__(Paths(), invalid) is NotImplemented
        assert Paths.__add__(Paths(), invalid) is NotImplemented
        assert Paths.__mul__(Paths(), invalid) is NotImplemented
        assert Paths.__rmul__(Paths(), invalid) is NotImplemented
        with raises(TypeError):
            _ = Paths() + invalid
        with raises(TypeError):
            _ = invalid + Paths()
        with raises(TypeError):
            _ = Paths() * invalid
        with raises(TypeError):
            _ = invalid * Paths()
    neg = -1
    with raises(ValueError):
        Paths.cast(neg)
    assert Paths() != neg and neg != Paths()
    for expr in (
            lambda: Paths() + (-1), lambda: (-1) + Paths(),
            lambda: Paths() * (-1), lambda: (-1) * Paths()):
        with raises(ValueError):
            expr()


def test_Equation_unhashable_data_and_to_paths_entries():
    u1 = Box('f', x, x, data=[1, 2])
    u2 = Box('f', x, x, data=[1, 2])
    u3 = Box('f', x, x, data=[1, 3])
    d1 = Box('f', x, x, data={'a': 1, 'b': 2})
    d2 = Box('f', x, x, data={'b': 2, 'a': 1})
    assert Equation(u1 >> Copy(x), Copy(x) >> u1 @ u1)
    assert Equation(u1, u2)
    assert not Equation(u1, u3)
    assert Equation(d1, d2)
    assert Equation(u1.dagger(), u2.dagger())
    assert u1.to_paths()[2].conjugate() == u1.dagger().to_paths()[2]
    assert "data=[1, 2]" in repr(u1.to_paths()[2])
    assert Equation(u1 + u2, Copy(x) >> u1 @ u2 >> Merge(x))
    assert Equation(u1.bubble(), u2.bubble())

    for diagram in (
            Id(x), Copy(x), Merge(x), Discard(x) >> Noise(x),
            Matrix(x, x, [[2]]), f, u1):
        _, _, paths = diagram.to_paths()
        assert all(isinstance(entry, Paths) for entry in paths.array.flat)


def test_structural_boxes():
    from hypothesis import given, settings, strategies as st
    from discopy import feedback
    from discopy.testable import assert_structural_boxes
    fbp = feedback.biproduct
    for mod in (Diagram.ar, fbp.Diagram):
        assert_structural_boxes(mod)
    for cls in (
            Matrix, Copy, Discard, Merge, Noise,
            fbp.Matrix, fbp.Copy, fbp.Discard, fbp.Merge, fbp.Noise):
        assert cls in cls.ar.structural_boxes

        @settings(max_examples=5, database=None, deadline=None)
        @given(st.just(cls), cls.strategy())
        def check(expected, box):
            assert isinstance(box, expected)

        check()
