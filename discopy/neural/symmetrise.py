# -*- coding: utf-8 -*-

"""
Stochastic symmetrisation of networks :cite:p:`Cornish24`: a network made
equivariant under a group by drawing an element ``g``, acting on its input
by the inverse of ``g`` and on its output by ``g``, then a Monte Carlo
average over its draws.

A draw is a :func:`sample` box, whose module ignores the values of its
input and reads only its batch shape: its noise is a fixed distribution
that the parameters do not move, so that the network is reparametrised and
its gradients are those of the deterministic network at the noise drawn.
:func:`haar` draws from the Haar measure of the orthogonal group,
:func:`symmetrise` is the diagram (39) of the paper along the trivial
homomorphism, i.e. along :math:`\\{e\\} \\to G`, and :func:`average` is its
expectation operator, estimated by ``m`` independent copies.

Summary
-------

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        sample
        gaussian
        haar
        act
        symmetrise
        average

Example
-------
The projection of two vectors in the plane on the first axis is not
equivariant under rotations. Symmetrised by draws from the Haar measure of
:math:`O(2)`, it is equivariant in distribution, and its average is half
the identity, the average of :math:`q P q^T` over the group:

>>> import numpy as np
>>> from discopy.group import LinearAction
>>> x = Dims(Dim(2, 2))
>>> first = Box('first', x, x, module=lambda v: [[1., 0.], [0., 0.]] @ v)
>>> rotate = LinearAction.left
>>> net = average(symmetrise(first, haar(x, 2), rotate, rotate), 100)
>>> np.random.seed(0)
>>> v = np.random.standard_normal((1, 2, 2))
>>> assert np.allclose(net.to_function()(v), v / 2, atol=.25)
"""

from __future__ import annotations

from collections.abc import Callable

import numpy

from discopy.group import gram_schmidt
from discopy.neural.network import (
    Box, Dim, Dims, Network, namespace, zeros)


def sample(name: str, dom: Dims, cod: Dims, draw: Callable) -> Box:
    """
    A box drawing a tensor of shape ``cod`` for each element of the batch
    of its input, whose values it ignores: the gradient of its input is
    zero, the noise being fixed rather than a function of it.

    Parameters:
        name : The name of the box.
        dom : The leg whose batch shape the draw reads.
        cod : The leg drawn.
        draw : The function from the batch shape and a tensor of the same
            framework, device and type to a tensor of shape ``batch + cod``.

    Example
    -------
    >>> import numpy as np
    >>> ones = sample('ones', Dims(3), Dims(2), lambda batch, like: np.ones(
    ...     batch + (2, )))
    >>> ones.forward(np.zeros((5, 3))).shape
    (5, 2)
    """
    shape = dom.inside[0].inside

    def module(x):
        return draw(tuple(x.shape)[:x.ndim - len(shape)], x)

    return Box(name, dom, cod, module=module,
               vjp=lambda x, _: zeros(x, tuple(x.shape)))


def gaussian(dom: Dims, cod: Dims) -> Box:
    """
    The :func:`sample` of a tensor of standard normal entries of shape
    ``cod``, with PyTorch on a PyTorch tensor and NumPy otherwise: JAX
    draws need an explicit key, so a JAX network passes its own ``draw`` to
    :func:`sample` instead.

    Parameters:
        dom : The leg whose batch shape the draw reads.
        cod : The leg drawn.

    Example
    -------
    >>> import numpy as np
    >>> gaussian(Dims(3), Dims(Dim(2, 2))).forward(np.zeros((5, 3))).shape
    (5, 2, 2)
    """
    def draw(batch, like):
        shape = batch + cod.inside[0].inside
        xp = namespace(like)
        if xp.__name__ == "torch":
            return xp.randn(shape, dtype=like.dtype, device=like.device)
        return numpy.random.standard_normal(shape)

    return sample('gaussian', dom, cod, draw)


def haar(dom: Dims, d: int, copies: int = 0) -> Box:
    """
    The :func:`sample` of an orthogonal matrix from the Haar measure of
    :math:`O(d)`, by :func:`~discopy.group.gram_schmidt` of a
    :func:`gaussian` :cite:p:`Mezzadri07`, or of ``copies`` of them stacked
    for the Haar measure of the product of as many copies of :math:`O(d)`.

    Parameters:
        dom : The leg whose batch shape the draw reads.
        d : The dimension.
        copies : The number of factors stacked, none for a single matrix.

    Example
    -------
    >>> import numpy as np
    >>> q = haar(Dims(3), 4, copies=2).forward(np.zeros((5, 3)))
    >>> assert q.shape == (5, 2, 4, 4)
    >>> assert np.allclose(q @ q.swapaxes(-1, -2), np.eye(4))
    """
    shape = (copies, d, d) if copies else (d, d)
    noise = gaussian(dom, Dims(Dim(*shape)))
    return Box('haar', dom, Dims(Dim(*shape)),
               module=lambda x: gram_schmidt(
                   noise.module(x)),  # ty: ignore[call-non-callable]
               vjp=noise.vjp)


def act(name: str, action: Callable, group: Dims, x: Dims,
        inverse: bool = False) -> Box:
    """
    A box from an element of a group and a tensor to the tensor it acts on,
    by an ``action`` with an ``inverse``, e.g. a
    :class:`~discopy.group.LinearAction`.

    Parameters:
        name : The name of the box.
        action : The action, from an element and a tensor to a tensor.
        group : The leg of the group elements.
        x : The leg acted on.
        inverse : Whether to act by the inverse.

    Example
    -------
    >>> import numpy as np
    >>> g, x = Dims(Dim(2, 2)), Dims(2)
    >>> flip = np.array([[0., 1.], [1., 0.]])
    >>> act('flip', lambda g, v: v @ g.T, g, x).forward(flip, np.eye(2)[0])
    array([0., 1.])
    """
    act_by = action.inverse if inverse else action
    return Box(name, group @ x, x, module=act_by)


def symmetrise(k: Network, gamma: Network, act_x: Callable,
               act_y: Callable) -> Network:
    """
    The symmetrisation of a network ``k`` by a draw ``gamma`` of a group
    element ``g`` for its input ``x``, along the trivial homomorphism:
    ``g`` acts on ``x`` by its inverse, ``k`` runs and ``g`` acts on its
    output, i.e. :math:`g \\cdot k(g^{-1} \\cdot x)`. It is equivariant in
    distribution whenever ``gamma`` is, e.g. a :func:`haar` draw, and when
    ``gamma`` is itself a symmetrisation it is the recursive procedure of
    :cite:t:`Cornish24`, remark 5.6.

    Parameters:
        k : The network from ``x`` to ``y`` to symmetrise.
        gamma : The draw from ``x`` to the group.
        act_x : The action on ``x``, with an ``inverse``, e.g. a
            :class:`~discopy.group.LinearAction`.
        act_y : The action on ``y``.

    Example
    -------
    >>> import numpy as np
    >>> from discopy.group import LinearAction
    >>> x, g = Dims(Dim(2, 2)), Dims(Dim(2, 2))
    >>> k = Box('k', x, x, module=lambda v: v)
    >>> rotate = LinearAction.left
    >>> net = symmetrise(k, haar(x, 2), rotate, rotate)
    >>> v = np.random.standard_normal((3, 2, 2))
    >>> assert np.allclose(net.to_function()(v), v)
    """
    x, group = k.dom, gamma.cod
    return Network.copy(x) >> gamma @ x >> Network.copy(group) @ x\
        >> group @ act('act_x', act_x, group, x, inverse=True)\
        >> group @ k >> act('act_y', act_y, group, k.cod)


def average(network: Network, m: int) -> Network:
    """
    The Monte Carlo estimate of the expectation operator of
    :cite:t:`Cornish24`, definition 4.13: ``m`` independent copies of a
    network with one output leg, averaged. Trained with a convex loss, the
    loss of the average is the upper bound (53) of the paper on the loss of
    the expectation, exact as ``m`` grows or when the network is
    deterministic.

    Parameters:
        network : The network to average, with one output leg.
        m : The number of copies.

    Example
    -------
    >>> import numpy as np
    >>> coin = sample('coin', Dims(1), Dims(1), lambda batch, like: (
    ...     np.random.random(batch + (1, )) < .5).astype(float))
    >>> np.random.seed(0)
    >>> mean = average(coin, 100).to_function()(np.zeros((1, 1)))
    >>> assert abs(mean.item() - .5) < .2
    """
    if m < 1:
        raise ValueError(f"Expected at least one copy, got {m}.")
    y = network.cod
    mean = Box('mean', y ** m, y, module=lambda *ys: sum(ys) / m)
    return Network.copy(network.dom, m)\
        >> Network.tensor(*m * [network]) >> mean
