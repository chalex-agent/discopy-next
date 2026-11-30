# -*- coding: utf-8 -*-

"""
Belief propagation: the sum-product algorithm as a network with a trace.

A constraint satisfaction problem is a tensor network: a tensor per factor,
a wire per node, and contracting it sums over the assignments, weighted.
That contraction is :func:`marginals`, one ``einsum`` per node. Sum-product
:cite:p:`Pearl88` computes it by passing messages instead: a round is a
network on the messages, :func:`sum_product` is its trace, and
:meth:`~discopy.neural.network.Network.unroll` runs it for a number of
rounds.

The law is that on a factor table whose incidence graph is a tree, the
rounds of :func:`sum_product` give the :func:`marginals`, exactly, as soon
as there are as many rounds as the :func:`radius` of the tree. On a graph
with cycles they give an approximation.

The messages are logarithms, so that the zero a trace starts from is the
uniform message and a node adds what its factors send it.

Sum-product is one :class:`Semiring` of several: :func:`reply` contracts a
factor over any of them, e.g. :data:`MAX_PLUS` for the most likely
assignment and :data:`MIN_PLUS` for the shortest paths of Bellman-Ford, and
:func:`transform` is the integral transform of a polynomial span over any
of them, which a graph network computes with learned arguments.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Semiring

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    sum_product
    marginals
    radius
    diameter
    eccentricities
    exclusive
    belief
    reply
    transform
    weigh
    logsumexp

Example
-------
A path of three nodes with two states each, the middle one in both factors:

>>> import numpy as np
>>> factors = ((0, 1), (1, 2))
>>> tensors = np.array([[1., 2.], [3., 4.]]), np.array([[5., 6.], [7., 8.]])
>>> network = sum_product(factors, states=2)
>>> network.dom, network.cod
(Dims(Dim(2, 2), Dim(2, 2)), Dims(Dim(2), Dim(2), Dim(2)))
>>> beliefs = network.to_function(rounds=radius(factors))(*tensors)
>>> assert np.allclose(beliefs, marginals(factors, *tensors))
>>> np.round(beliefs[1], 3)
array([0.328, 0.672])
>>> network.arg.draw(
...     doctest="docs/_static/neural/sum-product.svg", figsize=(8, 6))

.. image:: /_static/neural/sum-product.svg
    :align: center
"""

from __future__ import annotations

import operator
from string import ascii_letters
from typing import Callable, NamedTuple

from discopy.monoidal import Dim
from discopy.neural.network import Box, Dims, Network, Trace, namespace
from discopy.neural.wiring import Span, memberships, table_of


def logsumexp(x, axes):
    """
    The logarithm of the sum of the exponentials of ``x`` over ``axes``,
    the largest taken off first, so that no term overflows.

    Parameters:
        x : An array of numpy, PyTorch or JAX.
        axes : The axes to sum over.

    Example
    -------
    >>> import numpy as np
    >>> logsumexp(np.log([[1., 3.], [2., 2.]]), (1, )).round(3).tolist()
    [1.386, 1.386]
    """
    array = namespace(x)
    top = array.amax(x, axes)
    top = array.where(array.isfinite(top), top, array.zeros_like(top))
    shape = list(x.shape)
    for axis in axes:
        shape[axis] = 1
    return top + array.log(array.exp(x - top.reshape(shape)).sum(axes))


def _sum(x, axes):
    return x.sum(axes)


def _amax(x, axes):
    return namespace(x).amax(x, axes)


def _amin(x, axes):
    return namespace(x).amin(x, axes)


class Semiring(NamedTuple):
    """
    A commutative semiring on arrays: ``times`` is ``⊗``, elementwise, and
    ``plus`` sums with ``⊕`` over some axes, e.g. ``(+, ×)`` on the reals,
    ``(logsumexp, +)`` on their logarithms, ``(max, +)`` and ``(min, +)`` on
    the tropical numbers :cite:p:`DudzikVelickovic22`.

    Parameters:
        name : The name of the semiring.
        times : Its multiplication, a function of two arrays.
        plus : Its sum over axes, a function of an array and a tuple of
               axes.
        zero : The unit of ``⊕``, which ``⊗`` absorbs.
        one : The unit of ``⊗``.

    Example
    -------
    >>> import numpy as np
    >>> x = np.array([[1., 2.], [3., 4.]])
    >>> [float(s.plus(s.times(x, x), (0, 1)))
    ...  for s in (REAL, MAX_PLUS, MIN_PLUS)]
    [30.0, 8.0, 2.0]
    """
    name: str
    times: Callable
    plus: Callable
    zero: float
    one: float


REAL = Semiring("real", operator.mul, _sum, 0., 1.)
""" The real numbers with ``+`` and ``×``. """

LOG = Semiring("log", operator.add, logsumexp, -float("inf"), 0.)
""" The logarithms of the positive reals: sum-product in log space. """

MAX_PLUS = Semiring("max-plus", operator.add, _amax, -float("inf"), 0.)
""" The tropical numbers with ``max`` and ``+``: max-product in log space. """

MIN_PLUS = Semiring("min-plus", operator.add, _amin, float("inf"), 0.)
""" The tropical numbers with ``min`` and ``+``: shortest paths. """


def transform(span: Span, semiring: Semiring, *arguments, mask=None):
    """
    The integral transform of a polynomial span over a semiring
    :cite:p:`DudzikVelickovic22`: every argument pulled back to the
    messages, folded by ``⊗`` and summed by ``⊕`` onto the outputs.

    An argument of rank ``r`` has shape ``(*batch, n, ..., n, width)``, with
    ``r`` axes of nodes; it is laid along the axes of the message it reads
    at, broadcast along the others, so that the pullback costs no gather.
    The batch axes of the arguments broadcast against each other, as
    numpy's do.
    The result has shape ``(*batch, n, ..., n, width)``, an axis of nodes
    per kept axis: when it keeps them all, it is the messages themselves,
    folded and not yet summed, which a network may transform before its
    own sum.

    Parameters:
        span : The span, see :class:`~discopy.neural.wiring.Span`.
        semiring : The semiring of the transform.
        arguments : One array per argument of the span, of numpy, PyTorch
                    or JAX.
        mask : An optional boolean array of shape ``(*batch, n, ..., n)``,
               an axis per axis of a message, false at the messages to
               leave out of the sum.

    Raises:
        ValueError : If the span is not well formed, see
                     :meth:`~discopy.neural.wiring.Span.check`, or there is
                     not one array per argument.

    Example
    -------
    One step of Floyd-Warshall: the distance of every edge through every
    intermediate node, ``d[j, k] = min_i d[j, i] + d[i, k]``, is the
    transform over :data:`MIN_PLUS` of the triplets that read the edges
    ``(1, 0)`` and ``(0, 2)`` of the message ``(i, j, k)``.

    >>> import numpy as np
    >>> from discopy.neural.wiring import Span
    >>> inf = float("inf")
    >>> d = np.array([[0., 1., inf], [inf, 0., 2.], [5., inf, 0.]])[..., None]
    >>> paths = Span(3, ((1, 0), (0, 2)), (1, 2))
    >>> transform(paths, MIN_PLUS, d, d)[..., 0].tolist()
    [[0.0, 1.0, 3.0], [7.0, 0.0, 2.0], [5.0, 6.0, 0.0]]
    """
    span.check()
    if len(arguments) != len(span.arguments):
        raise ValueError(f"Expected {len(span.arguments)} arguments, "
                         f"got {len(arguments)}.")
    array = namespace(arguments[0])
    folded = None
    for along, argument in zip(span.arguments, arguments):
        lead = argument.ndim - len(along) - 1
        order = sorted(range(len(along)), key=along.__getitem__)
        argument = array.moveaxis(
            argument, [lead + k for k in order],
            [lead + k for k in range(len(along))])
        shape = list(argument.shape[:lead]) + [1] * span.arity + [
            argument.shape[-1]]
        for k, axis in enumerate(sorted(along)):
            shape[lead + axis] = argument.shape[lead + k]
        argument = argument.reshape(shape)
        folded = argument if folded is None else semiring.times(
            folded, argument)
    if mask is not None:
        folded = array.where(mask[..., None], folded, array.full_like(
            folded, semiring.zero))
    axes = tuple(axis - span.arity - 1 for axis in range(span.arity)
                 if axis not in span.keep)
    return semiring.plus(folded, axes) if axes else folded


def exclusive(*messages) -> tuple:
    """
    What a node sends each of its factors: the sum of the messages of all
    the others, zero when there is none. The others are summed rather than
    the factor's own subtracted from the total, which an impossible state,
    of logarithm minus infinity, would turn into no number at all.

    Parameters:
        messages : The message of each factor of the node, a logarithm.

    Example
    -------
    >>> import numpy as np
    >>> [int(sent) for sent in exclusive(*np.array([1, 2, 4]))]
    [6, 5, 3]
    """
    zero = namespace(messages[0]).zeros_like(messages[0])
    return tuple(sum(messages[:i] + messages[i + 1:], zero)
                 for i in range(len(messages)))


def normalise(weights):
    """ Divide positive weights by their sum along the last axis. """
    return weights / weights.sum(-1)[..., None]


def weigh(message):
    """
    The weights of a message, i.e. its exponential, up to a factor: the
    largest logarithm is taken off first, so that a sharp message, of
    logarithms too low to exponentiate, keeps its ratios.

    Parameters:
        message : The logarithms of positive weights, along the last axis.

    Example
    -------
    >>> import numpy as np
    >>> weigh(np.array([-801., -800.])).round(3).tolist()
    [0.368, 1.0]
    """
    array = namespace(message)
    return array.exp(message - array.amax(message, -1)[..., None])


def belief(*messages):
    """
    The belief of a node: the product of the messages of all its factors,
    normalised, i.e. the softmax of their sum.

    Parameters:
        messages : The message of each factor of the node, a logarithm.

    Example
    -------
    >>> import numpy as np
    >>> belief(np.log([1., 3.]), np.log([2., 2.]))
    array([0.25, 0.75])
    """
    return normalise(weigh(sum(messages)))


def reply(tensor, *messages, semiring: Semiring | None = None) -> tuple:
    """
    What a factor sends each of its nodes: its tensor contracted with the
    messages of all the others.

    By default the contraction is sum-product, normalised, the tensor
    positive and the messages logarithms. Over a ``semiring`` the tensor
    and the messages are its elements, the tensor is multiplied with the
    messages of the others by ``⊗`` and summed by ``⊕`` over their axes, and
    nothing is normalised: over :data:`LOG` this is the default reply, up to
    normalisation, with the tensor as a logarithm.

    Parameters:
        tensor : The tensor of the factor, one axis per node.
        messages : The message of each node of the factor, at most as many
            as the letters an ``einsum`` names axes with.
        semiring : The semiring to contract over, by default sum-product
            in log space, normalised.

    Example
    -------
    >>> import numpy as np
    >>> tensor, zero = np.array([[1., 0.], [1., 2.]]), np.zeros(2)
    >>> [np.exp(message).tolist() for message in reply(tensor, zero, zero)]
    [[0.25, 0.75], [0.5, 0.5]]

    One step of Bellman-Ford: the weights of the edges of a graph, a factor
    on (sender, receiver), and the distances of the senders.

    >>> weights = np.array([[0., 1.], [4., 0.]])
    >>> distance = np.array([0., float("inf")])
    >>> reply(weights, distance, zero, semiring=MIN_PLUS)[1].tolist()
    [0.0, 1.0]
    """
    if len(messages) > len(ascii_letters):
        raise ValueError(f"A factor holds at most {len(ascii_letters)} "
                         f"nodes, got {len(messages)}.")
    if semiring is not None:
        arity = len(messages)

        def contract(slot):
            others = tuple(k for k in range(arity) if k != slot)
            span = Span(arity, (tuple(range(arity)), ) + tuple(
                (k, ) for k in others), (slot, ))
            return transform(span, semiring, tensor[..., None], *(
                messages[k][..., None] for k in others))[..., 0]
        return tuple(map(contract, range(arity)))
    array, axes = namespace(tensor), ascii_letters[:len(messages)]
    weights = list(map(weigh, messages))

    def to(slot):
        others = [k for k in range(len(messages)) if k != slot]
        return array.log(normalise(array.einsum(
            ",".join(["..." + axes] + ["..." + axes[k] for k in others])
            + "->..." + axes[slot], tensor, *(weights[k] for k in others))))

    return tuple(map(to, range(len(messages))))


def sum_product(factors, states: int) -> Network:
    """
    The sum-product algorithm on a factor table as a network with a trace,
    from the tensor of each factor to the belief of each node: the traced
    legs are the messages from the factors to the nodes, one per member of
    each factor, and a round sends them through :func:`exclusive` on every
    node, :func:`reply` on every factor and :func:`belief` on every node.

    Parameters:
        factors : The factor table, see
            :func:`~discopy.neural.wiring.table_of`, of any arities.
        states : The number of states of a node, at least two.

    Note
    ----
    Its :meth:`~discopy.neural.network.Network.unroll` runs the rounds from
    the uniform message, on tensors with any leading dimensions, e.g. a
    batch of problems on one table. A learned propagator is this network
    with other boxes on its factors.
    """
    if states < 2:
        raise ValueError(f"Expected at least two states, got {states}.")
    table = table_of(factors)
    nodes = memberships(table)
    message = Dims(states)
    tensors = Dims(*(Dim(*len(factor) * (states, )) for factor in table))
    ports = [(index, node) for index, factor in enumerate(table)
             for node in factor]
    state = message ** len(ports)

    def send(box, *legs) -> list:
        sent = box(*legs)
        return list(sent) if isinstance(sent, (list, tuple)) else [sent]

    @Network.from_callable(tensors @ state, message ** len(nodes) @ state)
    def body(*legs):
        old = dict(zip(ports, legs[len(table):]))
        asked, new = {}, {}
        for node, of in enumerate(nodes):
            box = Box('node', message ** len(of), message ** len(of),
                      module=exclusive)
            asked.update(zip(((index, node) for index in of), send(
                box, *(old[index, node] for index in of))))
        for index, factor in enumerate(table):
            box = Box('factor', tensors[index] @ message ** len(factor),
                      message ** len(factor), module=reply)
            new.update(zip(((index, node) for node in factor), send(
                box, legs[index], *(asked[index, node] for node in factor))))
        beliefs = [
            send(Box('belief', message ** len(of), message, module=belief),
                 *(new[index, node] for index in of))[0]
            for node, of in enumerate(nodes)]
        return (*beliefs, *(new[port] for port in ports))

    return Trace(body, mem=state)


def marginals(factors, *tensors) -> list:
    """
    The marginal of each node in the tensor network of a factor table: the
    contraction of all the tensors but for the wire of the node,
    normalised, along a path of ``opt_einsum`` when it is installed. This
    is what :func:`sum_product` computes on a tree.

    Parameters:
        factors : The factor table, see
            :func:`~discopy.neural.wiring.table_of`.
        tensors : The tensor of each factor, positive, one axis per node.

    Example
    -------
    >>> import numpy as np
    >>> tensor = np.array([[1., 0.], [1., 2.]])
    >>> [marginal.tolist() for marginal in marginals(((0, 1), ), tensor)]
    [[0.25, 0.75], [0.5, 0.5]]
    """
    table = table_of(factors)
    if len(tensors) != len(table):
        raise ValueError(
            f"Expected {len(table)} tensors, got {len(tensors)}.")
    operands = [x for pair in zip(tensors, map(list, table)) for x in pair]
    try:
        # pylint: disable-next=import-outside-toplevel  # an optional extra
        from opt_einsum import contract
    except ImportError:
        contract = namespace(tensors[0]).einsum
    return [normalise(contract(*operands, [node]))
            for node in range(len(memberships(table)))]


def eccentricities(factors) -> list[int]:
    """
    The eccentricity of every node, then of every factor, in the incidence
    graph of a factor table: how far the farthest of the others is, each
    membership one step.

    Parameters:
        factors : The factor table, see
            :func:`~discopy.neural.wiring.table_of`, connected.

    Example
    -------
    >>> eccentricities(((0, 1), (1, 2)))
    [4, 2, 4, 3, 3]
    """
    table = table_of(factors)
    nodes = memberships(table)
    edges = {("node", node): [("factor", index) for index in of]
             for node, of in enumerate(nodes)}
    edges.update({("factor", index): [("node", node) for node in factor]
                  for index, factor in enumerate(table)})

    def eccentricity(start):
        seen, frontier, steps = {start}, [start], -1
        while frontier:
            frontier = [y for x in frontier for y in edges[x]
                        if y not in seen and not seen.add(y)]
            steps += 1
        if len(seen) < len(edges):
            raise ValueError("The factor table is not connected.")
        return steps

    return list(map(eccentricity, edges))


def diameter(factors) -> int:
    """
    The diameter of the incidence graph of a factor table, the largest of
    its :func:`eccentricities`: the longest of the shortest paths between
    its nodes and factors.

    Parameters:
        factors : The factor table, see
            :func:`~discopy.neural.wiring.table_of`, connected.

    Example
    -------
    >>> diameter(((0, 1), (1, 2)))
    4
    """
    return max(eccentricities(factors))


def radius(factors) -> int:
    """
    The radius of the incidence graph of a factor table, the least of its
    :func:`eccentricities`, which on a tree is half the :func:`diameter`,
    rounded up: the number of rounds after which :func:`sum_product` is
    exact on a tree, and not one before, since a round takes a message two
    steps, from a factor to a node and from the node on to its other
    factors.

    Parameters:
        factors : The factor table, see
            :func:`~discopy.neural.wiring.table_of`, connected.

    Example
    -------
    >>> radius(((0, 1), (1, 2)))
    2
    """
    return min(eccentricities(factors))
