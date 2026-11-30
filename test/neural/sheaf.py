# -*- coding: utf-8 -*-

"""
Sheaf diffusion by message passing against the dense normalised sheaf
Laplacian, built from the coboundary as Neural Sheaf Diffusion defines it.
"""

from pytest import importorskip, mark, raises

EDGES = [(0, 1), (0, 3), (1, 2), (1, 3), (2, 4)]
N = 6  # node 5 is isolated


def dense(torch, kind, maps, inc, d):
    """ (D + I)^-1/2 delta^T delta (D + I)^-1/2, delta the coboundary. """
    full = torch.diag_embed(maps) if kind == "diag" else maps
    position = {(int(v), int(u)): i
                for i, (v, u) in enumerate(zip(inc.rows, inc.cols))}
    delta = torch.zeros(len(EDGES) * d, N * d, dtype=maps.dtype)
    for e, (v, u) in enumerate(EDGES):
        delta[e * d:(e + 1) * d, v * d:(v + 1) * d] = full[position[v, u]]
        delta[e * d:(e + 1) * d, u * d:(u + 1) * d] = -full[position[u, v]]
    laplacian = delta.T @ delta
    scale = torch.zeros_like(laplacian)
    for v in range(N):
        block = laplacian[v * d:(v + 1) * d, v * d:(v + 1) * d]
        vals, vecs = torch.linalg.eigh(block + torch.eye(d, dtype=maps.dtype))
        scale[v * d:(v + 1) * d, v * d:(v + 1) * d] = (
            vecs @ torch.diag(vals.pow(-0.5)) @ vecs.T)
    return scale @ laplacian @ scale


def fixed(torch, sign):
    """ (D + I)^-1/2 (D + sign A) (D + I)^-1/2 on the graph. """
    adjacency = torch.zeros(N, N, dtype=torch.float64)
    for v, u in EDGES:
        adjacency[v, u] = adjacency[u, v] = 1
    degree = adjacency.sum(1)
    scale = torch.diag((degree + 1).pow(-0.5))
    return scale @ (torch.diag(degree) + sign * adjacency) @ scale


def apply(torch, node, edge, inc, stalk):
    from discopy.neural.sheaf import diffuse
    basis = torch.eye(N * stalk, dtype=torch.float64)
    x = basis.reshape(N * stalk, N, stalk).permute(1, 2, 0)
    return diffuse(x, node, edge, inc).permute(2, 0, 1).reshape(
        N * stalk, N * stalk).T


@mark.parametrize("kind", ["diag", "orth", "general"])
def test_diffuse_is_the_normalised_sheaf_laplacian(kind):
    torch = importorskip("torch")
    from discopy.neural.sheaf import blocks, householder, incidence
    d, gen = 3, torch.Generator().manual_seed(0)
    inc = incidence(EDGES, N)
    size = len(inc.rows)
    maps = torch.randn(size, d, generator=gen, dtype=torch.float64)
    if kind == "orth":
        maps = householder(maps, d)
    elif kind == "general":
        maps = torch.randn(size, d, d, generator=gen, dtype=torch.float64)
    node, edge = blocks(kind, maps, inc)
    assert torch.allclose(
        apply(torch, node, edge, inc, d), dense(torch, kind, maps, inc, d))


def test_edge_weights_scale_the_orthogonal_maps():
    torch = importorskip("torch")
    from discopy.neural.sheaf import blocks, householder, incidence
    d, gen = 2, torch.Generator().manual_seed(1)
    inc = incidence(EDGES, N)
    maps = householder(
        torch.randn(len(inc.rows), 1, generator=gen, dtype=torch.float64), d)
    half = torch.rand(len(inc.rows), 1, generator=gen, dtype=torch.float64)
    weights = half * half[inc.reverse]
    node, edge = blocks("orth", maps, inc, weights)
    scaled = maps * weights.unsqueeze(-1)
    assert torch.allclose(apply(torch, node, edge, inc, d),
                          dense(torch, "orth", scaled, inc, d))


def test_fixed_dimensions_are_signless_and_signed_laplacians():
    torch = importorskip("torch")
    from discopy.neural.sheaf import blocks, incidence
    d, gen = 2, torch.Generator().manual_seed(2)
    inc = incidence(EDGES, N)
    maps = torch.randn(len(inc.rows), d, d, generator=gen,
                       dtype=torch.float64)
    node, edge = blocks("general", maps, inc, low=True, high=True)
    full = apply(torch, node, edge, inc, d + 2).reshape(N, d + 2, N, d + 2)
    learned = dense(torch, "general", maps, inc, d).reshape(N, d, N, d)
    assert torch.allclose(full[:, :d, :, :d], learned)
    assert torch.allclose(full[:, d, :, d], fixed(torch, 1))
    assert torch.allclose(full[:, d + 1, :, d + 1], fixed(torch, -1))
    assert not full[:, :d, :, d:].any() and not full[:, d:, :, :d].any()


def test_sheaf_diffusion_trains():
    torch = importorskip("torch")
    from discopy.neural.sheaf import SheafDiffusion, incidence
    torch.manual_seed(0)
    inc = incidence(EDGES, N)
    x, y = torch.randn(N, 4), torch.tensor([0, 1, 0, 1, 0, 1])
    for kind in ("diag", "orth", "general"):
        net = SheafDiffusion(kind, 4, 2, d=2, hidden=4, layers=2, low=True)
        sheaf, others = net.grouped_parameters()
        assert {id(p) for p in sheaf} == {
            id(p) for p in net.restrictions.parameters()}
        assert len(sheaf) + len(others) == len(list(net.parameters()))
        optimiser = torch.optim.Adam(net.parameters(), lr=0.05)
        for _ in range(50):
            optimiser.zero_grad()
            loss = torch.nn.functional.nll_loss(net(x, inc), y)
            loss.backward()
            optimiser.step()
        assert (net.eval()(x, inc).argmax(1) == y).all()
    with raises(ValueError):
        SheafDiffusion("orth", 4, 2, d=1, hidden=4, layers=2)
    with raises(ValueError):
        SheafDiffusion("free", 4, 2, d=2, hidden=4, layers=2)
