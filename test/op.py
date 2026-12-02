from pytest import raises

from discopy import op
from discopy.abc import Nat
from discopy.testable import Testable
from discopy.matrix import Matrix
from discopy.python.finset import Function


def test_enrolled():
    """ The opposites of integer matrices are checked by the matrix. """
    enrolled = Testable.enrolled()
    for level in (
            op.Category, op.Monoidal, op.Symmetric, op.Markov, op.Comarkov):
        assert level[Matrix[int]] in enrolled


def test_FinSet_op():
    FinSetOp, one, two = op.Markov[Function], Nat(1), Nat(2)
    assert FinSetOp.copy(one) == FinSetOp(Function([0, 0], 2, 1))
    assert FinSetOp.swap(one, two) == FinSetOp(Function.swap(two, one))
    assert FinSetOp.discard(two).dom == two
    assert FinSetOp.discard(two).cod == Nat(0)
    assert op.Comarkov.merge(one).inside == FinSetOp.copy(one)


def test_transparency():
    for arrow in (
            op.Markov[Matrix[int]].copy(Nat(1)),
            op.Markov.copy(Nat(1)), op.Comarkov.merge(Nat(1))):
        assert eval(repr(arrow), type(arrow).environment()) == arrow


def test_wrong_category():
    with raises(TypeError):
        op.Markov[Function](Matrix[int].id(1))
    with raises(TypeError):
        op.Comarkov[Matrix[int]].id(1) >> op.Markov[Matrix[int]].id(1)
