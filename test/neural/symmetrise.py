import numpy as np
from pytest import importorskip

from discopy.group import LinearAction, Orthogonal, gram_schmidt
from discopy.neural.network import Box, Dim, Dims
from discopy.neural.symmetrise import average, gaussian, haar, symmetrise

D = 3
X = G = Dims(Dim(D, D))
LEFT = LinearAction.left
RNG = np.random.default_rng(0)
W = RNG.normal(size=(D * D, D * D))


def mlp(v):
    return np.tanh(v.reshape(*v.shape[:-2], D * D) @ W).reshape(v.shape)


K = Box('k', X, X, module=mlp)
CANONICAL = Box('canonical', X, G, module=gram_schmidt)


def orthogonal():
    import random
    return Orthogonal[D].sample(random.Random(1)).matrix


def test_canonicalisation_is_equivariant():
    f, g = symmetrise(K, CANONICAL, LEFT, LEFT).to_function(), orthogonal()
    x = RNG.normal(size=(5, D, D))
    assert not np.allclose(mlp(g @ x), g @ mlp(x))
    assert np.allclose(f(g @ x), g @ f(x))


def test_recursive_gamma_is_equivariant():
    noisy = Box('gamma1', X, G, module=lambda v: gram_schmidt(mlp(v) + 1.))
    gamma = symmetrise(noisy, CANONICAL, LEFT, LEFT)
    f, g = symmetrise(K, gamma, LEFT, LEFT).to_function(), orthogonal()
    x = RNG.normal(size=(5, D, D))
    assert np.allclose(f(g @ x), g @ f(x))


def test_stability():
    equivariant = Box('k', X, X, module=lambda v: v @ W[:D, :D])
    f = symmetrise(equivariant, haar(X, D), LEFT, LEFT).to_function()
    x = RNG.normal(size=(5, D, D))
    assert np.allclose(f(x), x @ W[:D, :D])


def test_average_is_invariant_in_distribution():
    f = average(symmetrise(K, haar(X, D), LEFT, LEFT), 100).to_function()
    x, g = RNG.normal(size=(1, D, D)), orthogonal()
    np.random.seed(0)
    left = f(g @ x)
    np.random.seed(1)
    right = g @ f(x)
    assert np.abs(left - right).max() < .3
    assert np.abs(left).max() > .3
    assert not np.allclose(mlp(g @ x), g @ mlp(x), atol=.3)


def test_torch_gradients():
    torch = importorskip("torch")
    from discopy.neural.torch import Module
    layer = torch.nn.Linear(D * D, D * D)
    k = Box('k', X, X, module=lambda v: layer(v.flatten(-2)).unflatten(
        -1, (D, D)))
    gamma = Box('gamma', X, G, module=lambda v: gram_schmidt(
        v + gaussian(X, G).module(v)))
    net = average(symmetrise(k, gamma, LEFT, LEFT), 4)
    module = Module(net)
    out = module(torch.randn(8, D, D))
    out.square().sum().backward()
    assert out.shape == (8, D, D)
    assert layer.weight.grad is not None and layer.weight.grad.abs().sum() > 0


def test_average_needs_a_copy():
    from pytest import raises
    with raises(ValueError):
        average(K, 0)


def test_gaussian_on_jax_draws_numpy():
    jnp = importorskip("jax.numpy")
    out = gaussian(Dims(3), Dims(2)).module(jnp.zeros((4, 3)))
    assert isinstance(out, np.ndarray) and out.shape == (4, 2)


def test_haar_copies_act_on_both_sides():
    both = LinearAction.both_sides
    g = haar(X, D, copies=2).module(RNG.normal(size=(5, D, D)))
    x = RNG.normal(size=(5, D, D))
    assert np.allclose(both(g, x), g[:, 0] @ x @ g[:, 1].swapaxes(-1, -2))
    assert np.allclose(both.inverse(g, both(g, x)), x)
