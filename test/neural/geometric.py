# -*- coding: utf-8 -*-

"""
Recursive networks run along the blocks of a group action: the block
operators, and every wiring computing what the reference network does.
"""

from pytest import importorskip, raises

from discopy.group import Product, Symmetric, Wreath

WIDTHS = (4, 6, 8, 5)
LINES = Wreath[Symmetric[2], Symmetric[2]]


def sudoku():
    from discopy.neural.wiring import Block
    return sum((Block((2, 2, 2, 2), keep).members()
                for keep in ((0, 1), (2, 3), (0, 2))), ())


def same(torch, s, t):
    assert type(s) is type(t)
    for a, b in zip(s, t):
        assert a.shape == b.shape
        assert torch.allclose(a, b, rtol=0, atol=1e-12)


def test_operators():
    torch = importorskip("torch")
    from discopy.neural.geometric import (
        Shift, pairs, pool, spread, unview, view)
    from discopy.neural.wiring import Block
    x = torch.rand(2, 24, 3, dtype=torch.float64)
    for keep in ((), (0, ), (1, 2), (0, 2), (0, 1, 2)):
        block = Block((2, 3, 4), keep)
        assert torch.equal(unview(block, view(block, x)), x)
        means = pool(block, x, mean=True)
        assert torch.allclose(means * block.size, pool(block, x))
        for m, members in enumerate(block.members()):
            for v in members:
                assert torch.allclose(spread(block, means)[:, v],
                                      means[:, m])
                assert torch.allclose(pairs(block, x, x)[:, v], sum(
                    torch.relu(x[:, v] + x[:, w]) for w in members))
    down, right = Shift((2, 3, 4), 0, 1), Shift((2, 3, 4), 2, -2)
    grid = x.view(2, 2, 3, 4, 3)
    assert torch.equal(down(x).view(2, 2, 3, 4, 3)[:, 0], grid[:, 1])
    assert not down(x).view(2, 2, 3, 4, 3)[:, 1].any()
    assert torch.equal(right(x).view(2, 2, 3, 4, 3)[..., 2:, :],
                       grid[..., :2, :])
    assert not right(x).view(2, 2, 3, 4, 3)[..., :2, :].any()


def test_shift_past_the_grid_reads_zero():
    torch = importorskip("torch")
    from discopy.neural.geometric import Shift
    x = torch.rand(2, 24, 3, dtype=torch.float64)
    for axis, step in ((0, 3), (0, -3), (1, 4), (2, -6)):
        assert torch.equal(Shift((2, 3, 4), axis, step)(x),
                           torch.zeros_like(x))


def test_stencil_reads_every_neighbour():
    torch = importorskip("torch")
    from itertools import product
    from discopy.neural.geometric import stencil
    shape, x = (3, 4), torch.rand(2, 12, 5, dtype=torch.float64)
    grid = x.view(2, 3, 4, 5)
    for wrap, radius in product((False, True), (1, 2)):
        out = stencil(shape, x, radius, wrap).view(2, 3, 4, -1, 5)
        offsets = list(product(range(-radius, radius + 1), repeat=2))
        for (i, j), (k, (di, dj)) in product(
                product(range(3), range(4)), enumerate(offsets)):
            a, b = i + di, j + dj
            if wrap:
                expected = grid[:, a % 3, b % 4]
            elif 0 <= a < 3 and 0 <= b < 4:
                expected = grid[:, a, b]
            else:
                expected = torch.zeros(2, 5, dtype=x.dtype)
            assert torch.equal(out[:, i, j, k], expected)
    rolled = torch.roll(grid, (1, -2), (1, 2)).reshape(2, 12, 5)
    assert torch.equal(
        stencil(shape, rolled, wrap=True).view(2, 3, 4, 9, 5),
        torch.roll(stencil(shape, x, wrap=True).view(2, 3, 4, 9, 5),
                   (1, -2), (1, 2)))


def test_peer_and_factor():
    torch = importorskip("torch")
    from discopy.neural.geometric import Factors, Geometric, Peers
    from discopy.neural.recursion import FactorNet, PeerNet
    from discopy.neural.wiring import primal
    units, group = sudoku(), Product[LINES, LINES]

    class GeometricPeerNet(Geometric, PeerNet):
        group = Product[LINES, LINES]

    class GeometricFactorNet(Geometric, FactorNet):
        geometry = Factors.of(units, group)

    torch.manual_seed(0)
    x = torch.rand(3, 16, 4, dtype=torch.float64).round()
    for reference, geometric, wiring in (
            (PeerNet, GeometricPeerNet, primal(units)),
            (FactorNet, GeometricFactorNet, units)):
        for halt in (False, True):
            ref = reference(WIDTHS, wiring, 4, 2, 4, 2, halt=halt).double()
            geo = geometric(WIDTHS, wiring, 4, 2, 4, 2, halt=halt).double()
            geo.load_state_dict(ref.state_dict())
            ref.split = True
            s, t = ref.initial(x), geo.initial(x)
            for _ in range(2):
                s, t = ref.cycle(s), geo.cycle(t)
            same(torch, s, t)
            out, mine = ref.run(x), geo.run(x)
            sum(h.sm.sum() + h.bce.sum() for h in out[2]).backward()
            sum(h.sm.sum() + h.bce.sum() for h in mine[2]).backward()
            for p, q in zip(ref.parameters(), geo.parameters()):
                assert (p.grad is None) == (q.grad is None)
                assert p.grad is None or torch.allclose(
                    p.grad, q.grad, rtol=0, atol=1e-12)
        ref = reference(WIDTHS, wiring, 4, 0, 4, 2).double()
        geo = geometric(WIDTHS, wiring, 4, 0, 4, 2).double()
        geo.load_state_dict(ref.state_dict())
        ref.split = True
        same(torch, ref.cycle(ref.initial(x)), geo.cycle(geo.initial(x)))
    geo = GeometricFactorNet(WIDTHS, units, 4, 2, 4, 2).double()
    s = geo.initial(x)
    assert torch.equal(FactorNet.round(geo, s).units, geo.round(s).units)
    assert GeometricPeerNet(WIDTHS, primal(units), 4, 2, 4, 2).geometry \
        == Peers.of(primal(units), group)
    with raises(ValueError, match="as many peers"):
        Peers.of(((1, ), (0, 2), (1, )), Symmetric[3])
    for wrong in (((1, 1), (0, 2), (1, 0)), ((1, 3), (0, 2), (1, 0))):
        with raises(ValueError, match="distinct points"):
            Peers.of(wrong, Symmetric[3])

    class Padded(Geometric, FactorNet):
        group = Symmetric[3]

    with raises(ValueError, match="padded"):
        Padded(WIDTHS, ((0, 1), (1, 2)), 4, 2, 4, 2)


def test_grid():
    torch = importorskip("torch")
    from discopy.neural.geometric import Factors, Geometric, Port, Shift
    from discopy.neural.recursion import PortState, Recursion
    from discopy.neural.wiring import Block

    side, shape = 3, (3, 3)
    shifts = tuple(Shift(shape, axis, step)
                   for axis in (0, 1) for step in (-1, 1))
    rows, columns, grid = (Block(shape, keep) for keep in ((0, ), (1, ), ()))

    class Grid(Recursion):
        """ A grid: its neighbours, and its rows, columns and the whole
        grid pooled by a mean, the round written out by hand. """
        def __init__(self, *args):
            super().__init__(*args, factors=("line", "readout"), halt=True)

        @torch.no_grad()
        def initial(self, x):
            rows_, cells, w = len(x), side * side, self.widths
            zeros = torch.zeros((), dtype=x.dtype)
            return PortState(zeros.expand(rows_, cells, 7, w.dim),
                             zeros.expand(rows_, cells, w.dim),
                             zeros.expand(rows_, cells, w.state_dim),
                             self.encoder(x),
                             self.y0.expand(rows_, cells, w.y_dim))

        def reply(self, module, block, beliefs):
            embedded, member = module.parts(beliefs.reshape(-1, 4))
            embedded = embedded.view(len(beliefs), -1, 8)
            member = member.view(len(beliefs), -1, 8)
            pooled = module.pool(view_mean(block, embedded))
            return module.rho[2](torch.relu(member + spread(block, pooled)))

        def round(self, s):
            belief, state = self.cell(s.cells, s.state, s.clue, s.answer)
            replies = [self.reply(self.line, rows, s.units),
                       self.reply(self.line, columns, s.units),
                       self.reply(self.readout, grid, s.units)]
            cells = torch.stack([f(belief) for f in shifts] + replies, 2)
            return PortState(cells, belief, state, s.clue, s.answer)

    from discopy.neural.geometric import pool, spread

    def view_mean(block, x):
        return pool(block, x, mean=True)

    class GeometricGrid(Geometric, Grid):
        geometry = Factors(shifts + tuple(
            Port(name, block, True) for name, block in (
                ("line", rows), ("line", columns), ("readout", grid))))

    torch.manual_seed(1)
    ref = Grid(WIDTHS, 5, 3, 4, 2).double()
    geo = GeometricGrid(WIDTHS, 5, 3, 4, 2).double()
    geo.load_state_dict(ref.state_dict())
    assert GeometricGrid.geometry.modules == ("line", "readout")
    x = torch.rand(2, 9, 5, dtype=torch.float64).round()
    s, t = ref.initial(x), geo.initial(x)
    for _ in range(3):
        s, t = ref.cycle(s), geo.cycle(t)
    same(torch, s, t)
    a, b = ref.act_step(ref.initial(x), x), geo.act_step(geo.initial(x), x)
    assert all(torch.allclose(e, f, rtol=0, atol=1e-12)
               for e, f in zip(a[1], b[1]))

    class Neighbours(Grid):
        """ The grid with its neighbours only, no factor. """
        def __init__(self, *args):
            Recursion.__init__(self, *args, halt=True)

        @torch.no_grad()
        def initial(self, x):
            s = super().initial(x)
            return s._replace(cells=s.cells[:, :, :len(shifts)])

        def round(self, s):
            belief, state = self.cell(s.cells, s.state, s.clue, s.answer)
            cells = torch.stack([f(belief) for f in shifts], 2)
            return PortState(cells, belief, state, s.clue, s.answer)

    class GeometricNeighbours(Geometric, Neighbours):
        geometry = Factors(shifts)

    ref = Neighbours(WIDTHS, 5, 3, 4, 2).double()
    geo = GeometricNeighbours(WIDTHS, 5, 3, 4, 2).double()
    geo.load_state_dict(ref.state_dict())
    s, t = ref.initial(x), geo.initial(x)
    for _ in range(3):
        s, t = ref.cycle(s), geo.cycle(t)
    same(torch, s, t)


def test_equivariant_layers_span_the_orbits():
    torch = importorskip("torch")
    from discopy.neural.geometric import Equivariant, partitions
    bell = {1: 1, 2: 2, 3: 5, 4: 15}
    for k, l in ((1, 0), (2, 0), (1, 1), (2, 1), (1, 2), (2, 2), (3, 1)):
        assert len(partitions(k + l)) == bell[k + l]
        for n in range(1, k + l + 1):
            action = Symmetric[n].action()
            orbits = action.tensor(*[action] * (k + l - 1)).orbits() \
                if k + l > 1 else action.orbits()
            indicators = torch.zeros(len(orbits), n ** (k + l))
            for i, orbit in enumerate(orbits):
                indicators[i, list(orbit)] = 1
            layer = Equivariant(k, l, 1, 1, bias=False).double()
            operators = []
            for p in range(len(layer.weight)):
                with torch.no_grad():
                    layer.weight.zero_()
                    layer.weight[p] = 1
                    basis = torch.eye(n ** k, dtype=torch.float64)
                    images = layer(basis.view(-1, *(n, ) * k, 1))
                operators.append(images.reshape(n ** k, -1).T.flatten())
            operators = torch.stack(operators).float()
            rank = torch.linalg.matrix_rank
            assert rank(operators) == rank(indicators) == len(orbits)
            assert rank(torch.cat([operators, indicators])) == len(orbits)
            if n == k + l:
                assert len(orbits) == bell[k + l]


def test_equivariant_layers_commute_with_permutations():
    torch = importorskip("torch")
    from discopy.neural.geometric import Equivariant
    for k, l in ((-1, 0), (0, -1), (0, 1)):
        with raises(ValueError):
            Equivariant(k, l, 1, 1)
    torch.manual_seed(0)
    for k, l in ((2, 2), (2, 0), (1, 2), (3, 1), (2, 3)):
        for mean in (False, True):
            layer = Equivariant(k, l, 3, 2, mean=mean).double()
            torch.nn.init.normal_(layer.bias)
            x = torch.randn(4, *(5, ) * k, 3, dtype=torch.float64)
            g = torch.randperm(5)

            def act(t, order):
                for axis in range(1, order + 1):
                    t = t.index_select(axis, g)
                return t
            assert torch.allclose(layer(act(x, k)), act(layer(x), l))
            assert torch.autograd.gradcheck(
                layer, (x[:1, ..., :1].expand(1, *x.shape[1:-1], 3)
                        .clone().requires_grad_(), ))


def test_equivariant_boxes_compose_to_an_invariant_network():
    torch = importorskip("torch")
    from discopy.neural.geometric import equivariant
    from discopy.neural.torch import Module
    torch.manual_seed(0)
    net = Module(equivariant("edges", 2, 2, 2, 4)
                 >> equivariant("readout", 2, 0, 4, 3, mean=True)).double()
    x, g = torch.randn(3, 6, 6, 2, dtype=torch.float64), torch.randperm(6)
    assert net(x).shape == (3, 3)
    assert torch.allclose(net(x[:, g][:, :, g]), net(x))
