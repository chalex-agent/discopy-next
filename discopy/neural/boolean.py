# -*- coding: utf-8 -*-

"""
Boolean circuits as networks, learned by reverse derivative ascent
:cite:p:`WilsonZanasi21`.

The legs of a circuit carry arrays of booleans, i.e. vectors over
:math:`\\mathbb{Z}_2`, and its boxes are the generators of boolean circuits:
:func:`xor` is the sum, :func:`conj` the product and
:meth:`Network.copy <discopy.neural.network.Network.copy>` the copy.
Each box comes with its reverse derivative over :math:`\\mathbb{Z}_2` as
its ``vjp``, so
:meth:`~discopy.neural.network.Network.to_lens` is the reverse derivative of
the whole circuit, built compositionally: the copy sums its gradients by XOR
in :meth:`Lens.copy <discopy.neural.network.Lens.copy>`, as minus is plus over
:math:`\\mathbb{Z}_2`. That is the reverse derivative of the circuit's
polynomial, which is that of the boolean function only on a *safe* circuit,
where no AND reads two wires reachable from the same input.

A box whose reverse derivative is not built compositionally, e.g. a black box
from a library, takes the brute-force one of :func:`rdiff`, from one
evaluation per input bit. :func:`basis` and :func:`parity` are the two
boxes of the lookup-table model of :cite:t:`WilsonZanasi21`, see
:func:`table`. One step of reverse derivative ascent is
:meth:`~discopy.neural.network.Learner.descent` at rate ``True``: the change
of the weights for an error ``f(θ, x) + y`` is added to them by XOR.

Summary
-------

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        xor
        conj
        parity
        basis
        table
        black_box
        rdiff

Example
-------
A half adder sums two bits into their XOR and their carry, their AND.

>>> import numpy as np
>>> x = Dims(2)
>>> a, b = np.array([True, True]), np.array([False, True])
>>> half_adder = Network.copy(x @ x) >> xor(x) @ conj(x)
>>> half_adder.to_function()(a, b)
(array([ True, False]), array([False,  True]))
>>> half_adder.to_lens().put(a, b, np.array([True, False]), b)
(array([ True,  True]), array([ True,  True]))
"""

from __future__ import annotations

import operator
from functools import partial, reduce

from discopy.neural.network import Box, Dims, Network, namespace
from discopy.utils import tuplify, untuplify


def xor_vjp(left, right, gradient):
    """
    The reverse derivative of XOR: the gradient goes to both inputs.

    >>> xor_vjp(True, False, True)
    (True, True)
    """
    del left, right
    return gradient, gradient


def conj_vjp(left, right, gradient):
    """
    The reverse derivative of AND: each input gets the gradient where the
    other is true.

    >>> conj_vjp(True, False, True)
    (False, True)
    """
    return right & gradient, left & gradient


def parity_vjp(tensor, gradient):
    """
    The reverse derivative of :func:`parity`: the gradient goes to every bit.

    >>> import numpy as np
    >>> parity_vjp(np.zeros(3, dtype=bool), np.array([True]))
    array([ True,  True,  True])
    """
    return namespace(tensor).broadcast_to(gradient, tensor.shape)


def xor(x: Dims) -> Box:
    """
    The sum over :math:`\\mathbb{Z}_2` of two legs ``x``, bitwise.

    >>> import numpy as np
    >>> t, f = np.array([True]), np.array([False])
    >>> xor(Dims(1)).to_lens().put(t, f, t)
    (array([ True]), array([ True]))
    """
    return Box('xor', x @ x, x, module=operator.xor, vjp=xor_vjp)


def conj(x: Dims) -> Box:
    """
    The product over :math:`\\mathbb{Z}_2` of two legs ``x``, i.e. their
    bitwise AND.

    >>> import numpy as np
    >>> t, f = np.array([True]), np.array([False])
    >>> conj(Dims(1)).to_lens().put(t, f, t)
    (array([False]), array([ True]))
    """
    return Box('and', x @ x, x, module=operator.and_, vjp=conj_vjp)


def parity_module(tensor):
    """
    The XOR of the bits on the last axis, kept as an axis of one.

    >>> import numpy as np
    >>> parity_module(np.array([[True, True], [True, False]]))
    array([[False],
           [ True]])
    """
    return namespace(tensor).sum(tensor, -1)[..., None] % 2 == 1


def parity(n: int) -> Box:
    """
    The sum over :math:`\\mathbb{Z}_2` of ``n`` bits, i.e. their parity,
    whose reverse derivative copies the gradient to every bit.

    >>> import numpy as np
    >>> bits = np.array([True, True, True])
    >>> lens = parity(3).to_lens()
    >>> lens.get(bits), lens.put(bits, np.array([True]))
    (array([ True]), array([ True,  True,  True]))
    """
    return Box(
        'parity', Dims(n), Dims(1), module=parity_module, vjp=parity_vjp)


def basis_module(tensor):
    """
    The one-hot vector of the number whose bits, least significant first,
    are on the last axis.

    >>> import numpy as np
    >>> basis_module(np.array([True, True]))
    array([False, False, False,  True])
    """
    xp, width = namespace(tensor), tensor.shape[-1]
    index = xp.sum(tensor * 2 ** xp.arange(width), -1)
    return xp.arange(2 ** width) == index[..., None]


def basis(a: int) -> Box:
    """
    The basis vector of :math:`\\mathbb{Z}_2^{2^a}` indexed by ``a`` bits,
    least significant first, with the brute-force reverse derivative of
    :func:`rdiff`, which is what the reference implementation computes.

    >>> import numpy as np
    >>> basis(2).to_function()(np.array([False, True]))
    array([False, False,  True, False])
    """
    return black_box('basis', Dims(a), Dims(2 ** a), basis_module)


def table(a: int, b: int) -> Network:
    """
    The lookup table ``eval`` of :cite:t:`WilsonZanasi21`, from ``a`` input
    bits then ``b`` legs of :math:`2^a` weights to ``b`` output bits: the
    ``j``-th output is the weight of the ``j``-th leg at the index the input
    bits spell. It is safe: the weights and the input reach each AND by
    different paths.

    >>> import numpy as np
    >>> f = table(1, 2).to_lens()
    >>> x = np.array([True])
    >>> w0, w1 = np.array([False, True]), np.array([True, False])
    >>> f.get(x, w0, w1)
    (array([ True]), array([False]))
    >>> f.put(x, w0, w1, np.array([True]), np.array([True]))
    (array([False]), array([False,  True]), array([False,  True]))
    >>> table(1, 0).to_lens().put(x)
    array([False])
    """
    n = Dims(2 ** a)
    return basis(a) @ n ** b >> Network.copy(n, b) @ n ** b\
        >> Network.permutation(
            [i // 2 + (i % 2) * b for i in range(2 * b)], [n] * (2 * b))\
        >> Network.id().tensor(*b * [conj(n) >> parity(2 ** a)])


def rdiff(module, arity: int, *tensors) -> tuple:
    """
    The brute-force reverse derivative over :math:`\\mathbb{Z}_2` of a
    boolean function, ``rdiffB`` of :cite:t:`WilsonZanasi21`: the gradient
    of an input bit is the parity of the output bits that flip with it and
    whose gradient is true. It evaluates the ``module`` once on a batch of
    one flip per input bit, so the module must broadcast over leading axes.

    Parameters:
        module : The boolean function, from ``arity`` arrays to some.
        arity : The number of inputs.
        tensors : The inputs, then one gradient per output.

    Example
    -------
    >>> import numpy as np
    >>> t, f = np.array([True]), np.array([False])
    >>> rdiff(operator.and_, 2, t, f, t)
    (array([False]), array([ True]))
    >>> rdiff(lambda x: (), 1, t)
    array([False])
    """
    inputs, gradients = tensors[:arity], tensors[arity:]
    outputs = tuplify(module(*inputs))

    def gradient(k):
        flips = namespace(inputs[k]).eye(inputs[k].shape[-1], dtype=bool)
        flipped = tuplify(module(*(
            x[..., None, :] ^ flips if i == k else x[..., None, :]
            for i, x in enumerate(inputs))))
        return reduce(operator.xor, (
            namespace(z).sum((y[..., None, :] ^ z) & dy[..., None, :], -1)
            % 2 == 1 for y, z, dy in zip(outputs, flipped, gradients)),
            namespace(inputs[k]).zeros_like(inputs[k], dtype=bool))

    return untuplify(tuple(map(gradient, range(arity))))


def black_box(name: str, dom: Dims, cod: Dims, module) -> Box:
    """
    A box of a boolean function whose reverse derivative is that of
    :func:`rdiff`, one evaluation a bit: what the reference implementation
    of :cite:t:`WilsonZanasi21` runs on an unsafe circuit.

    >>> import numpy as np
    >>> f = black_box('and', Dims(1, 1), Dims(1), operator.and_)
    >>> t = np.array([True])
    >>> f.to_lens().put(t, t, t)
    (array([ True]), array([ True]))
    """
    return Box(name, dom, cod, module=module,
               vjp=partial(rdiff, module, len(dom)))
