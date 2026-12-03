# -*- coding: utf-8 -*-

from itertools import product

import numpy as np

from discopy import para
from discopy.neural.boolean import (
    basis, black_box, conj, parity, rdiff, table, xor)
from discopy.neural.network import Dims, Learner, Network


def bits(*values):
    return tuple(np.array([v], dtype=bool) for v in values)


def brute_force(network):
    """ The reverse derivative of the circuit's boolean function. """
    f = network.to_function()
    return black_box('f', network.dom, network.cod, f).to_lens()


def test_safe_circuit_is_brute_force():
    x = Dims(1)
    # a, then two copies of (a xor b) and c: a is read twice, safely.
    circuit = xor(x) @ x >> conj(x) >> Network.copy(x)
    circuit = Network.copy(x) @ x @ x >> x @ circuit
    for inputs in product((False, True), repeat=3):
        for gradients in product((False, True), repeat=3):
            args = bits(*inputs, *gradients)
            assert np.array_equal(circuit.to_lens().put(*args),
                                  brute_force(circuit).put(*args))


def test_unsafe_circuit_is_not():
    """ x and x is x as a boolean function, but its polynomial is x²,
    whose reverse derivative over Z2 is 2x = 0: the safety condition. """
    x = Dims(1)
    square = Network.copy(x) >> conj(x)
    t = bits(True, True)
    assert square.to_lens().put(*t) == np.array([False])
    assert brute_force(square).put(*t) == np.array([True])


def test_rdiff_matches_reference_definition():
    """ rdiffB: the i-th gradient is the parity of (f(x) + f(x + e_i)) dy. """
    rng = np.random.default_rng(0)
    for _ in range(20):
        a, b = 5, 3
        matrix = rng.integers(0, 2, (b, a)).astype(bool)
        f = lambda v: matrix.astype(int) @ v[..., None] % 2 == 1  # noqa
        g = lambda v: f(v)[..., 0] & v[..., :b]  # noqa
        x, dy = rng.integers(0, 2, a).astype(bool), rng.integers(
            0, 2, b).astype(bool)
        expected = [((g(x) ^ g(x ^ np.eye(a, dtype=bool)[i])) & dy).sum()
                    % 2 == 1 for i in range(a)]
        assert list(rdiff(g, 1, x, dy)) == expected


def test_parity_and_basis():
    v = np.array([[True, False, True], [True, True, True]])
    assert parity(3).to_function()(v).tolist() == [[False], [True]]
    assert basis(3).to_function()(v).argmax(-1).tolist() == [5, 7]


def test_table_learns_any_function_in_one_pass():
    """ RDA on the lookup table writes the error into the weight of each
    pattern it sees, so one pass over every pattern fits any function. """
    rng = np.random.default_rng(1)
    target = rng.integers(0, 2, (8, 2)).astype(bool)
    model = table(3, 2)
    step = Learner.reverse(para.Markov[Network](
        Dims(3), model.cod, param=Dims(8, 8), inside=model)).descent(True)
    weights = (np.zeros(8, dtype=bool), ) * 2
    patterns = [np.array([(i >> k) & 1 for k in range(3)], dtype=bool)
                for i in range(8)]
    for i, x in enumerate(patterns):
        error = tuple(p ^ t for p, t in zip(
            step.inside.get(x, *weights), bits(*target[i])))
        weights = step.inside.put(x, *weights, *error)[1:]
    assert np.array_equal(np.stack(weights, -1), target)
    assert all(np.array_equal(
        np.concatenate(model.to_function()(x, *weights)), target[i])
        for i, x in enumerate(patterns))


def test_copy_sums_in_z2():
    """ Two equal gradients on a copy cancel, as 1 + 1 = 0 in Z2: summing
    them as integers or by OR would leave a one. """
    x = Dims(2)
    a, b = np.array([True, False]), np.array([True, True])
    fan_out = Network.copy(x) @ x >> x @ conj(x)
    da, db = fan_out.to_lens().put(a, b, a, a)
    assert da.tolist() == [False, False] and db.tolist() == [True, False]
