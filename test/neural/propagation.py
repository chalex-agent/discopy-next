# -*- coding: utf-8 -*-

import random

import numpy as np
from pytest import importorskip, raises

from discopy.neural import propagation
from discopy.neural.network import Dim, Dims, Trace
from discopy.neural.propagation import (
    LOG, MAX_PLUS, MIN_PLUS, REAL, belief, diameter, eccentricities,
    exclusive, marginals, radius, reply, sum_product, transform)
from discopy.neural.wiring import Span, edges, triplets


def random_tree(rng, n_factors=5, max_arity=3):
    """ A factor table whose incidence graph is a tree: every new factor
    holds one node there already and new ones. """
    table, n_nodes = [], 1
    for _ in range(n_factors):
        fresh = rng.randrange(max_arity)
        table.append(sorted(
            [rng.randrange(n_nodes), *range(n_nodes, n_nodes + fresh)]))
        n_nodes += fresh
    return tuple(map(tuple, table))


def random_tensors(rng, factors, states, batch=()):
    return [rng.uniform(.1, 2., batch + len(factor) * (states, ))
            for factor in factors]


def gap(beliefs, exact):
    return max(float(abs(b - e).max()) for b, e in zip(beliefs, exact))


def test_sum_product_is_the_contraction_on_trees():
    rng, numbers = random.Random(0), np.random.default_rng(0)
    for _ in range(20):
        factors, states = random_tree(rng), rng.choice([2, 3])
        tensors = random_tensors(numbers, factors, states)
        network, exact = sum_product(factors, states), marginals(
            factors, *tensors)
        assert network.cod == Dims(states) ** len(exact)
        assert radius(factors) == (diameter(factors) + 1) // 2
        for rounds in (radius(factors), radius(factors) + 3):
            beliefs = network.to_function(np.ndarray, rounds)(*tensors)
            assert gap(np.atleast_2d(beliefs), exact) < 1e-6
        if radius(factors) > 1:
            early = network.to_function(rounds=radius(factors) - 1)(*tensors)
            assert gap(np.atleast_2d(early), exact) > 1e-6


def test_sum_product_needs_its_rounds():
    factors = ((0, 1), (1, 2), (2, 3), (3, 4))
    tensors = random_tensors(np.random.default_rng(0), factors, 2)
    network, exact = sum_product(factors, 2), marginals(factors, *tensors)
    gaps = [gap(network.to_function(rounds=rounds)(*tensors), exact)
            for rounds in range(1, 5)]
    assert diameter(factors) == 8 and radius(factors) == 4
    assert min(gaps[:3]) > 1e-6 and gaps[3] < 1e-12


def test_a_reply_leaves_out_the_node_it_is_sent_to(monkeypatch):
    factors = ((0, 1), (1, 2), (1, 3))
    tensors = random_tensors(np.random.default_rng(0), factors, 3)
    exact, rounds = marginals(factors, *tensors), radius(factors)

    def echo(tensor, *messages):
        return tuple(sent + message for sent, message in zip(
            reply(tensor, *messages), messages))

    right = sum_product(factors, 3).to_function(rounds=rounds)(*tensors)
    monkeypatch.setattr(propagation, "reply", echo)
    wrong = sum_product(factors, 3).to_function(rounds=rounds)(*tensors)
    assert gap(right, exact) < 1e-12 < 1e-3 < gap(wrong, exact)


def test_sum_product_approximates_on_a_cycle():
    factors = ((0, 1), (0, 2), (1, 2))
    tensors = random_tensors(np.random.default_rng(0), factors, 2)
    beliefs = sum_product(factors, 2).to_function(rounds=50)(*tensors)
    assert 1e-6 < gap(beliefs, marginals(factors, *tensors)) < .1


def test_sum_product_on_a_batch():
    factors = ((0, ), (0, 1, 2), (2, 3))
    batch = random_tensors(np.random.default_rng(0), factors, 2, (4, ))
    network = sum_product(factors, 2)
    assert isinstance(network, Trace) and len(network.mem) == 6
    assert network.dom == Dims(2, Dim(2, 2, 2), Dim(2, 2))
    beliefs = network.to_function(rounds=radius(factors))(*batch)
    assert all(node.shape == (4, 2) for node in beliefs)
    for row in range(4):
        exact = marginals(factors, *(tensor[row] for tensor in batch))
        assert gap([node[row] for node in beliefs], exact) < 1e-12


def test_messages():
    assert exclusive(*np.array([1, 2, 4])) == (6, 5, 3)
    assert exclusive(np.array(5)) == (0, )
    impossible = np.array([-np.inf, 0.])
    assert all(np.array_equal(message, impossible) for message in exclusive(
        impossible, impossible, impossible))
    assert np.allclose(belief(np.log([1., 3.])), [.25, .75])
    tensor = np.array([[1., 0.], [1., 2.]])
    first, second = reply(tensor, np.log([1., 3.]), np.zeros(2))
    assert np.allclose(np.exp(first), [.25, .75])
    assert np.allclose(np.exp(second), [.4, .6])
    assert diameter(((0, ), )) == 1 == radius(((0, ), ))
    triangle = ((0, 1), (1, 2), (0, 2))
    assert diameter(triangle) == 3 == radius(triangle)
    assert eccentricities(((0, 1), (1, 2))) == [4, 2, 4, 3, 3]
    with raises(ValueError, match="not connected"):
        diameter(((0, 1), (2, 3)))


def test_sum_product_torch():
    torch = importorskip("torch")
    factors = ((0, 1), (1, 2))
    tensors = [torch.tensor(tensor, requires_grad=True) for tensor in
               random_tensors(np.random.default_rng(0), factors, 2)]
    network = sum_product(factors, 2)
    beliefs = network.to_function(torch.Tensor, radius(factors))(*tensors)
    exact = marginals(factors, *tensors)
    assert gap([b.detach() for b in beliefs], [e.detach() for e in exact])\
        < 1e-12
    gradients = [torch.randn(2, dtype=torch.float64) for _ in beliefs]
    expected = torch.autograd.grad(
        network.to_function(rounds=1)(*tensors), tensors, gradients)
    backprop = network.to_lens(torch.Tensor, rounds=1).put(
        *(tensor.detach() for tensor in tensors), *gradients)
    assert gap(backprop, expected) < 1e-9


def test_belief_of_sharp_messages():
    sharp = np.array([-800., -801.])
    assert np.allclose(belief(sharp), belief(sharp + 800))
    assert np.allclose(belief(sharp, sharp), belief(np.array([0., -2.])))
    impossible = np.array([-np.inf, -3.])
    assert np.array_equal(belief(impossible), [0., 1.])


def test_reply_of_a_wide_factor():
    for arity in (27, 52):
        sent = reply(np.ones(arity * (1, )), *arity * [np.zeros(1)])
        assert len(sent) == arity and all(np.allclose(s, 0) for s in sent)
    with raises(ValueError, match="at most 52 nodes, got 53"):
        reply(np.ones(53 * (1, )), *53 * [np.zeros(1)])


def test_marginals_wants_a_tensor_per_factor():
    factors, tensor = ((0, 1), (1, 2)), np.ones((2, 2))
    for tensors in ((tensor, ), (tensor, tensor, tensor)):
        with raises(ValueError, match=f"Expected 2 tensors, got {len(tensors)}"):
            marginals(factors, *tensors)


def test_sum_product_wants_two_states():
    for states in (1, 0):
        with raises(ValueError, match=f"at least two states, got {states}"):
            sum_product(((0, 1), ), states)


def test_reply_over_the_log_semiring_is_sum_product():
    rng = np.random.default_rng(1)
    for arity, states in ((1, 3), (2, 2), (3, 3), (4, 2)):
        tensor = rng.uniform(.1, 2., (5, ) + arity * (states, ))
        messages = [rng.normal(size=(5, states)) for _ in range(arity)]
        for sent, generic in zip(reply(tensor, *messages), reply(
                np.log(tensor), *messages, semiring=LOG)):
            expected = generic - LOG.plus(generic, (1, ))[:, None]
            assert np.allclose(sent, expected)


def floyd_warshall(weights):
    distance = [list(row) for row in weights]
    n = len(distance)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                distance[j][k] = min(distance[j][k],
                                     distance[j][i] + distance[i][k])
    return distance


def test_transform_over_min_plus_is_shortest_paths():
    rng = np.random.default_rng(2)
    for n in (1, 2, 5, 8):
        weights = np.where(rng.random((n, n)) < .4, rng.uniform(
            0, 9, (n, n)), np.inf)
        np.fill_diagonal(weights, 0)
        distance = weights[..., None]
        paths = Span(3, ((1, 0), (0, 2)), (1, 2))
        for _ in range(max(1, n.bit_length())):
            distance = transform(paths, MIN_PLUS, distance, distance)
        assert np.allclose(distance[..., 0], floyd_warshall(weights))


def test_transform_lays_arguments_along_their_axes():
    rng = np.random.default_rng(3)
    b, n, w = 2, 4, 3
    graph, node = rng.normal(size=(b, w)), rng.normal(size=(3, b, n, w))
    edge = rng.normal(size=(3, b, n, n, w))
    mask = rng.random((b, n, n)) < .7
    mask[:, 0] = True
    expected = (graph[:, None, None] + node[0][:, :, None] + node[1][:, None]
                + edge[0]).max(1, initial=-np.inf, where=mask[..., None])
    assert np.allclose(transform(edges(), MAX_PLUS, graph, node[0], node[1],
                                 edge[0], mask=mask), expected)
    expected = (graph[:, None, None, None] + node[0][:, :, None, None]
                + node[1][:, None, :, None] + node[2][:, None, None]
                + edge[0][:, :, :, None] + edge[1][:, :, None]
                + edge[2][:, None]).max(1)
    arguments = (graph, *node, *edge)
    assert np.allclose(transform(triplets(), MAX_PLUS, *arguments), expected)
    assert np.allclose(transform(triplets(), REAL, *arguments), np.einsum(
        "bw,biw,bjw,bkw,bijw,bikw,bjkw->bjkw", *arguments))
    unsummed = Span(3, triplets().arguments, (0, 1, 2))
    assert np.allclose(transform(unsummed, MAX_PLUS, *arguments).max(1),
                       expected)
    torch = importorskip("torch")
    tensors = list(map(torch.tensor, arguments))
    assert np.allclose(transform(triplets(), MAX_PLUS, *tensors).numpy(),
                       expected)
    assert transform(unsummed, MAX_PLUS, *tensors).shape == (b, n, n, n, w)


def test_transform_checks_its_span_and_arguments():
    x = np.zeros((2, 2, 1))
    with raises(ValueError, match="Expected 4 arguments, got 1"):
        transform(edges(), MAX_PLUS, x)
    with raises(ValueError, match="reads an axis twice"):
        transform(Span(2, ((0, 0), ), (1, )), MAX_PLUS, x)
    with raises(ValueError, match="an axis is not one of 2"):
        transform(Span(2, ((0, 2), ), (1, )), MAX_PLUS, x)


def test_reply_over_a_semiring_broadcasts_batches():
    rng = np.random.default_rng(4)
    tensor = rng.uniform(.1, 2., (3, 2))
    batched = [rng.normal(size=(5, 3)), rng.normal(size=(5, 2))]
    tiled = np.broadcast_to(np.log(tensor), (5, 3, 2))
    for sent, expected in zip(
            reply(np.log(tensor), *batched, semiring=LOG),
            reply(tiled, *batched, semiring=LOG)):
        assert sent.shape == (5, ) + expected.shape[1:]
        assert np.allclose(sent, expected)
    message = [rng.normal(size=3), rng.normal(size=2)]
    stacked = np.log(rng.uniform(.1, 2., (3, 3, 2)))
    for k, sent in enumerate(reply(stacked, *message, semiring=LOG)):
        for b in range(3):
            assert np.allclose(sent[b], reply(
                stacked[b], *message, semiring=LOG)[k])


def test_masked_transform_of_integers():
    weights = np.array([[0, 1], [4, 0]])[None, ..., None]
    mask = np.array([[[True, False], [True, True]]])
    found = transform(Span(2, ((0, 1), ), (1, )), MIN_PLUS, weights,
                      mask=mask)[0, :, 0]
    assert found.tolist() == [0.0, 0.0]
    torch = importorskip("torch")
    found = transform(Span(2, ((0, 1), ), (1, )), MAX_PLUS,
                      torch.tensor(weights), mask=torch.tensor(mask))
    assert found[0, :, 0].tolist() == [4.0, 0.0]
