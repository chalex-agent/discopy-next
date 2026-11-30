# -*- coding: utf-8 -*-

"""
Sheaf diffusion: a cell whose message is a learned restriction map per
incidence, as PyTorch modules.

A cellular sheaf on a graph gives every node and every edge a stalk
:math:`\\mathbb{R}^d`, and every incidence :math:`v \\trianglelefteq e` a
restriction map :math:`F_{v \\trianglelefteq e}`. A node :math:`u` sends its
neighbour :math:`v` the *transport* :math:`F_{v \\trianglelefteq e}^\\top
F_{u \\trianglelefteq e} x_u` of its stalk along :math:`e`, and the sheaf
Laplacian is what a node keeps minus what it receives:

.. math::

    (\\Delta_F x)_v = \\sum_{e = \\{v, u\\}} F_{v \\trianglelefteq e}^\\top
    (F_{v \\trianglelefteq e} x_v - F_{u \\trianglelefteq e} x_u).

Nothing here builds the :math:`nd \\times nd` Laplacian: :func:`blocks`
computes one block per node and one transport per incidence, normalised by
the augmented degrees :math:`(D_v + I)^{-1/2}`, and :func:`diffuse` gathers
and sums them, the message-passing form of *Sheaf-MPNN* (arXiv:2611.04670).
:class:`Restriction` learns the maps from the features at both ends of an
incidence, in three kinds: ``"diag"`` (diagonal), ``"orth"`` (in
:math:`O(d)`, by Householder reflections) and ``"general"``.
:class:`SheafDiffusion` is the discrete network of *Neural Sheaf Diffusion*
(Bodnar et al., NeurIPS 2022, arXiv:2202.04579), built in the order of its
official code, so that under one seed it draws the same initial weights.

A graph is a factor table of arity two, as in :mod:`~discopy.neural.wiring`:
its edges, each an increasing pair of nodes. :func:`incidence` reads it into
index tensors once.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Incidence
    Restriction
    EdgeWeight
    SheafDiffusion

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        incidence
        householder
        blocks
        diffuse

Example
-------
On a triangle with the constant sheaf, every map the identity, diffusion is
the augmented normalised graph Laplacian, which kills a constant signal
up to the augmentation:

>>> import torch  # doctest: +EXTRA
>>> inc = incidence([(0, 1), (0, 2), (1, 2)], 3)
>>> ones = torch.ones(inc.rows.shape[0], 1)
>>> node, edge = blocks("diag", ones, inc)
>>> diffuse(torch.ones(3, 1, 1), node, edge, inc).flatten().tolist()
[0.0, 0.0, 0.0]
"""

from __future__ import annotations

from typing import NamedTuple

import torch
from torch import nn
from torch.nn import functional as F

from discopy.neural.wiring import table_of

KINDS = ("diag", "orth", "general")
""" The kinds of restriction map. """

ACTIVATIONS = {"id": lambda x: x, "tanh": torch.tanh, "elu": F.elu}
""" The activations a :class:`Restriction` may end with. """


class Incidence(NamedTuple):
    """
    The incidences of a graph as index tensors: one per edge and end, i.e.
    one per directed edge :math:`v \\to u`, sorted by :math:`(v, u)`.

    Parameters:
        rows : The node :math:`v` of each incidence.
        cols : The other end :math:`u` of its edge.
        reverse : The index of the incidence :math:`u \\to v`.
        degree : The number of edges of each node, as floats.

    Example
    -------
    >>> inc = incidence([(0, 1)], 3)  # doctest: +EXTRA
    >>> inc.n_nodes, inc.reverse.tolist()
    (3, [1, 0])
    >>> inc.to("cpu").rows.device
    device(type='cpu')
    """
    rows: torch.Tensor
    cols: torch.Tensor
    reverse: torch.Tensor
    degree: torch.Tensor

    @property
    def n_nodes(self) -> int:
        """ The number of nodes. """
        return self.degree.shape[0]

    def to(self, device) -> Incidence:
        """
        The same incidences on ``device``.

        Parameters:
            device : A ``torch.device`` or its name.
        """
        return Incidence(self.rows.to(device), self.cols.to(device),
                         self.reverse.to(device), self.degree.to(device))


def incidence(edges, n_nodes: int) -> Incidence:
    """
    The :class:`Incidence` of a graph given by its edges.

    Parameters:
        edges : A factor table of arity two, each edge an increasing pair,
                see :func:`~discopy.neural.wiring.table_of`.
        n_nodes : The number of nodes, isolated ones included.

    Raises:
        ValueError : If an edge is not a pair, or is given twice.

    Example
    -------
    >>> inc = incidence([(0, 1), (1, 2)], 4)  # doctest: +EXTRA
    >>> inc.rows.tolist(), inc.cols.tolist(), inc.reverse.tolist()
    ([0, 1, 1, 2], [1, 0, 2, 1], [1, 0, 3, 2])
    >>> inc.degree.tolist()
    [1.0, 2.0, 1.0, 0.0]
    >>> incidence([(0, 1), (0, 1)], 2)
    Traceback (most recent call last):
        ...
    ValueError: edge 1 is given twice: (0, 1)
    """
    table, seen = table_of(edges), set()
    for index, edge in enumerate(table):
        if len(edge) != 2:
            raise ValueError(f"edge {index} is not a pair: {edge}")
        if edge in seen:
            raise ValueError(f"edge {index} is given twice: {edge}")
        seen.add(edge)
    directed = sorted(
        {(v, u) for edge in table for v, u in (edge, edge[::-1])})
    position = {pair: index for index, pair in enumerate(directed)}
    rows = torch.tensor([v for v, _ in directed], dtype=torch.long)
    cols = torch.tensor([u for _, u in directed], dtype=torch.long)
    reverse = torch.tensor(
        [position[u, v] for v, u in directed], dtype=torch.long)
    degree = torch.zeros(n_nodes).index_add_(
        0, rows, torch.ones(len(directed)))
    return Incidence(rows, cols, reverse, degree)


def householder(params: torch.Tensor, d: int) -> torch.Tensor:
    """
    Orthogonal matrices from :math:`d(d - 1) / 2` parameters each: the
    product of the Householder reflections whose vectors are the columns of
    the unit lower triangular matrix with these entries below the diagonal,
    row by row.

    It is ``torch_householder_orgqr`` of the official code of Neural Sheaf
    Diffusion, i.e. LAPACK's ``orgqr`` with :math:`\\tau = 2 / \\|v\\|^2`.

    Parameters:
        params : The parameters, ``(batch, d * (d - 1) // 2)``.
        d : The dimension.

    Example
    -------
    >>> q = householder(torch.randn(5, 3), 3)  # doctest: +EXTRA
    >>> eye = torch.eye(3).expand(5, 3, 3)
    >>> torch.allclose(q.transpose(1, 2) @ q, eye, atol=1e-6)
    True
    """
    rows, cols = torch.tril_indices(d, d, offset=-1, device=params.device)
    vectors = torch.eye(d, dtype=params.dtype, device=params.device).repeat(
        params.shape[0], 1, 1)
    vectors[:, rows, cols] = params
    tau = 2 / vectors.pow(2).sum(1)
    return torch.linalg.householder_product(  # pylint: disable=not-callable
        vectors, tau)


class Restriction(nn.Module):
    """
    The restriction maps of every incidence, learned from the features of
    both ends: ``act(Linear(2 * width -> size, bias=False))`` on
    :math:`[x_v, x_u]` gives the map :math:`F_{v \\trianglelefteq e}` of the
    incidence :math:`v \\to u`. A diagonal map has :math:`d` parameters, an
    orthogonal one :math:`d(d - 1) / 2` (see :func:`householder`), a general
    one :math:`d^2`.

    Parameters:
        kind : One of :data:`KINDS`.
        d : The dimension of the stalks.
        width : The features of a node.
        act : The activation, a key of :data:`ACTIVATIONS`.
        stalks : For a *sparse* learner, the number of rows a node's
                 features are a ``(stalks, width // stalks)`` matrix of; the
                 concatenation :math:`[x_v, x_u]` of an incidence is then
                 cut into ``stalks`` chunks of ``2 * width // stalks``,
                 summed before the linear map. This is what the official
                 ``LocalConcatSheafLearnerVariant`` does: the chunks mix the
                 two ends, and computing them otherwise would lose parity
                 with it.

    Example
    -------
    >>> inc = incidence([(0, 1), (1, 2)], 3)  # doctest: +EXTRA
    >>> x = torch.randn(3, 8)
    >>> [Restriction(kind, 2, 8)(x, inc).shape for kind in KINDS]
    [torch.Size([4, 2]), torch.Size([4, 2, 2]), torch.Size([4, 2, 2])]
    """
    def __init__(self, kind: str, d: int, width: int, act: str = "tanh",
                 stalks: int | None = None):
        # pylint: disable=too-many-arguments,too-many-positional-arguments
        super().__init__()
        if kind not in KINDS:
            raise ValueError(f"kind is one of {KINDS}, not {kind!r}")
        self.kind, self.d, self.stalks = kind, d, stalks
        self.act = ACTIVATIONS[act]
        size = {"diag": d, "orth": d * (d - 1) // 2, "general": d * d}[kind]
        inputs = 2 * width if stalks is None else 2 * width // stalks
        self.linear = nn.Linear(inputs, size, bias=False)

    def forward(self, x: torch.Tensor, inc: Incidence) -> torch.Tensor:
        """
        The maps ``(incidences, d)`` if diagonal, else ``(incidences, d,
        d)``.

        Parameters:
            x : The features of the nodes, ``(n_nodes, width)``.
            inc : The incidences.
        """
        pair = torch.cat([x[inc.rows], x[inc.cols]], 1)
        if self.stalks is not None:
            pair = pair.reshape(pair.shape[0], self.stalks, -1).sum(1)
        params = self.act(self.linear(pair))
        if self.kind == "diag":
            return params
        if self.kind == "orth":
            return householder(params, self.d)
        return params.view(-1, self.d, self.d)


class EdgeWeight(nn.Module):
    """
    A weight per edge in :math:`(0, 1)`, the product of
    ``sigmoid(Linear(2 * width -> 1, bias=False))`` at both its ends, which
    scales the restriction maps of an orthogonal sheaf.

    Parameters:
        width : The features of a node.

    Example
    -------
    >>> inc = incidence([(0, 1), (1, 2)], 3)  # doctest: +EXTRA
    >>> w = EdgeWeight(8)(torch.randn(3, 8), inc)
    >>> torch.equal(w, w[inc.reverse])
    True
    """
    def __init__(self, width: int):
        super().__init__()
        self.linear = nn.Linear(2 * width, 1, bias=False)

    def forward(self, x: torch.Tensor, inc: Incidence) -> torch.Tensor:
        """
        The weights ``(incidences, 1)``, equal on both ends of an edge.

        Parameters:
            x : The features of the nodes, ``(n_nodes, width)``.
            inc : The incidences.
        """
        half = torch.sigmoid(self.linear(
            torch.cat([x[inc.rows], x[inc.cols]], 1)))
        return half * half[inc.reverse]


def _inverse_sqrt(matrices: torch.Tensor) -> torch.Tensor:
    """ The inverse square root of symmetric positive matrices, as the
    official ``batched_sym_matrix_pow``: by SVD, zero on a null space. """
    vecs, vals, _ = torch.linalg.svd(  # pylint: disable=not-callable
        matrices)
    good = vals > vals.max(-1, True).values * vals.size(-1) * torch.finfo(
        vals.dtype).eps
    vals = vals.pow(-0.5).where(good, torch.zeros_like(vals))
    return (vecs * vals.unsqueeze(-2)) @ vecs.transpose(-2, -1)


def blocks(kind: str, maps: torch.Tensor, inc: Incidence,
           weights: torch.Tensor | None = None, low: bool = False,
           high: bool = False, jitter: torch.Tensor | None = None) -> tuple:
    """
    The normalised sheaf Laplacian as ``(node, edge)``: a block
    :math:`\\tilde D_v^{-1/2} D_v \\tilde D_v^{-1/2}` per node and a
    transport :math:`\\tilde D_v^{-1/2} F_{v \\trianglelefteq e}^\\top
    F_{u \\trianglelefteq e} \\tilde D_u^{-1/2}` per incidence :math:`v \\to
    u`, where :math:`D_v = \\sum_e F_{v \\trianglelefteq e}^\\top
    F_{v \\trianglelefteq e}` and :math:`\\tilde D_v = D_v + I`. Diagonal
    blocks are vectors ``(..., d)``, the others matrices ``(..., d, d)``.

    Each of ``low`` and ``high`` appends one fixed stalk dimension whose
    Laplacian is the augmented normalised :math:`D + A`, resp.
    :math:`D - A`, as the official ``add_lp`` and ``add_hp``; the blocks
    then cover :math:`d + low + high` dimensions.

    Parameters:
        kind : One of :data:`KINDS`.
        maps : The restriction maps, see :class:`Restriction`.
        inc : The incidences.
        weights : For ``"orth"``, ``None`` or a weight per incidence, see
                  :class:`EdgeWeight`.
        low : Whether to append the fixed :math:`D + A` dimension.
        high : Whether to append the fixed :math:`D - A` dimension.
        jitter : For ``"general"``, ``None`` or ``(d, )`` added to the
                 augmentation, as the official code does in training.

    Example
    -------
    On one edge with the constant sheaf, each node keeps half its stalk and
    gets half its neighbour's; a fixed :math:`D + A` dimension sends it with
    the opposite sign:

    >>> inc = incidence([(0, 1)], 2)  # doctest: +EXTRA
    >>> node, edge = blocks("diag", torch.ones(2, 1), inc, low=True)
    >>> node.round(decimals=4).tolist(), edge.round(decimals=4).tolist()
    ([[0.5, 0.5], [0.5, 0.5]], [[0.5, -0.5], [0.5, -0.5]])
    """
    # pylint: disable=too-many-arguments,too-many-positional-arguments
    # pylint: disable=too-many-locals
    rows, cols, n = inc.rows, inc.cols, inc.n_nodes
    dtype, device = maps.dtype, maps.device
    if kind == "diag":
        degree = torch.zeros(
            n, maps.shape[1], dtype=dtype, device=device).index_add(
                0, rows, maps ** 2)
        scale = (degree + 1).pow(-0.5)
        node = scale ** 2 * degree
        edge = scale[rows] * maps * maps[inc.reverse] * scale[cols]
    elif kind == "orth":
        if weights is None:
            degree = inc.degree.to(maps.dtype).unsqueeze(-1)
        else:
            degree = torch.zeros(n, 1, dtype=dtype, device=device).index_add(
                0, rows, weights ** 2)
            maps = maps * weights.unsqueeze(-1)
        scale = (degree + 1).pow(-0.5).view(-1, 1, 1)
        node = (scale.view(-1, 1) ** 2 * degree).expand(-1, maps.shape[1])
        edge = scale[rows] * (maps.transpose(1, 2) @ maps[inc.reverse]) \
            * scale[cols]
    elif kind == "general":
        d = maps.shape[1]
        degree = torch.zeros(n, d, d, dtype=dtype, device=device).index_add(
            0, rows, maps.transpose(1, 2) @ maps)
        bump = torch.ones(d, dtype=dtype, device=device) if jitter is None \
            else 1 + jitter
        scale = _inverse_sqrt(degree + torch.diag(bump))
        edge = (scale[rows] @ maps.transpose(1, 2) @ maps[inc.reverse]
                @ scale[cols]).clamp(-1, 1)
        node = (scale @ degree @ scale).clamp(-1, 1)
    else:
        raise ValueError(f"kind is one of {KINDS}, not {kind!r}")
    fixed = [sign for sign, on in ((1., low), (-1., high)) if on]
    if not fixed:
        return node, edge
    scale = (inc.degree + 1).pow(-0.5).to(maps.dtype)
    signs = torch.tensor(fixed, dtype=dtype, device=device)
    fixed_node = (scale ** 2 * inc.degree).unsqueeze(-1).expand(-1, len(fixed))
    fixed_edge = -(scale[rows] * scale[cols]).unsqueeze(-1) * signs
    return (_append(node, fixed_node), _append(edge, fixed_edge))


def _append(learned: torch.Tensor, fixed: torch.Tensor) -> torch.Tensor:
    """ The fixed diagonal ``fixed`` appended to the learned blocks, side
    by side if they are diagonals, else on the diagonal of a bigger block. """
    if learned.dim() == 2:
        return torch.cat([learned, fixed], 1)
    d, k = learned.shape[-1], fixed.shape[-1]
    out = learned.new_zeros(learned.shape[0], d + k, d + k)
    out[:, :d, :d] = learned
    out[:, d:, d:] = torch.diag_embed(fixed)
    return out


def diffuse(x: torch.Tensor, node: torch.Tensor, edge: torch.Tensor,
            inc: Incidence) -> torch.Tensor:
    """
    The Laplacian of :func:`blocks` applied to stalk features ``x``
    ``(n_nodes, d, channels)``: what each node keeps, ``node`` on its own
    stalk, minus the sum of the transports ``edge`` of its neighbours'
    stalks, by gathers and one scatter.

    Parameters:
        x : The features, ``(n_nodes, d, channels)``.
        node : The node blocks.
        edge : The transport of each incidence :math:`v \\to u`, which
               carries :math:`u`'s stalk to :math:`v`'s.
        inc : The incidences.

    Example
    -------
    The sign flip of an orthogonal sheaf on one edge: the signal that
    disagrees across it is harmonic, so diffusion leaves it alone.

    >>> inc = incidence([(0, 1)], 2)  # doctest: +EXTRA
    >>> flip = -torch.eye(2).expand(2, 2, 2)
    >>> flip[1] = torch.eye(2)
    >>> node, edge = blocks("orth", flip, inc)
    >>> x = torch.tensor([[[1.], [2.]], [[-1.], [-2.]]])
    >>> diffuse(x, node, edge, inc).abs().max().item()
    0.0
    """
    if edge.dim() == 2:
        messages = edge.unsqueeze(-1) * x[inc.cols]
    else:
        messages = edge @ x[inc.cols]
    received = torch.zeros_like(x).index_add(0, inc.rows, messages)
    kept = node.unsqueeze(-1) * x if node.dim() == 2 else node @ x
    return kept - received


class SheafDiffusion(nn.Module):
    # pylint: disable=too-many-instance-attributes
    """
    The discrete Neural Sheaf Diffusion network: an input map to ``hidden``
    channels on stalks of dimension :math:`d + low + high`, then ``layers``
    steps

    .. math::

        X_{t + 1} = (1 + \\tanh \\varepsilon_t) X_t
        - \\sigma(\\Delta_{F(t)} (I \\otimes W^t_1) X_t W^t_2),

    each learning its own sheaf :math:`F(t)` from :math:`X_t`, and a linear
    readout to log-probabilities.

    Its modules are built, so draw their initial weights, in the order of
    ``DiscreteDiagSheafDiffusion``, ``DiscreteBundleSheafDiffusion`` and
    ``DiscreteGeneralSheafDiffusion`` of the official code; a forward pass
    draws its dropout masks, and the general kind its jitter, in their order
    too.

    Parameters:
        kind : One of :data:`KINDS`.
        inputs : The input features of a node.
        outputs : The classes.
        d : The dimension of the learned stalks.
        hidden : The channels per stalk dimension.
        layers : The diffusion steps.
        low : Whether to append the fixed :math:`D + A` dimension.
        high : Whether to append the fixed :math:`D - A` dimension.
        input_dropout : The dropout on the input features.
        dropout : The dropout in and between the layers.
        left : Whether to learn :math:`W_1`, initialised to the identity.
        right : Whether to learn :math:`W_2`, initialised orthogonal.
        use_act : Whether :math:`\\sigma` is ELU, else the identity.
        second_linear : Whether to add a second input map.
        act : The activation of the restriction maps.
        sparse : Whether the restriction maps read the sparse input of
                 :class:`Restriction`.
        edge_weights : For ``"orth"``, whether to learn :class:`EdgeWeight`.

    Example
    -------
    >>> torch.manual_seed(0)  # doctest: +EXTRA +ELLIPSIS
    <torch._C.Generator object at ...>
    >>> inc = incidence([(0, 1), (1, 2), (0, 2)], 4)
    >>> net = SheafDiffusion("orth", inputs=5, outputs=3, d=2, hidden=4,
    ...                      layers=2, low=True)
    >>> net(torch.randn(4, 5), inc).shape
    torch.Size([4, 3])
    """
    def __init__(self, kind: str, inputs: int, outputs: int, d: int,
                 hidden: int, layers: int, low: bool = False,
                 high: bool = False, input_dropout: float = 0.,
                 dropout: float = 0., left: bool = True, right: bool = True,
                 use_act: bool = True, second_linear: bool = False,
                 act: str = "tanh", sparse: bool = False,
                 edge_weights: bool = True):
        # pylint: disable=too-many-arguments,too-many-positional-arguments
        # pylint: disable=too-many-locals
        super().__init__()
        if kind not in KINDS:
            raise ValueError(f"kind is one of {KINDS}, not {kind!r}")
        if kind != "diag" and d < 2:
            raise ValueError(f"a {kind} sheaf needs d > 1, not {d}")
        self.kind, self.d, self.layers = kind, d, layers
        self.low, self.high = low, high
        self.stalk = d + low + high
        self.input_dropout, self.dropout = input_dropout, dropout
        self.use_act, self.second_linear = use_act, second_linear
        width = hidden * self.stalk
        self.right = nn.ModuleList()
        self.left = nn.ModuleList()
        for _ in range(layers if right else 0):
            linear = nn.Linear(hidden, hidden, bias=False)
            nn.init.orthogonal_(linear.weight.data)
            self.right.append(linear)
        for _ in range(layers if left else 0):
            linear = nn.Linear(self.stalk, self.stalk, bias=False)
            nn.init.eye_(linear.weight.data)
            self.left.append(linear)
        self.restrictions = nn.ModuleList()
        self.weights = nn.ModuleList()
        for _ in range(layers):
            self.restrictions.append(Restriction(
                kind, d, width, act, stalks=self.stalk if sparse else None))
            if kind == "orth" and edge_weights:
                self.weights.append(EdgeWeight(width))
        self.epsilons = nn.ParameterList(
            nn.Parameter(torch.zeros(self.stalk, 1)) for _ in range(layers))
        self.lin1 = nn.Linear(inputs, width)
        if second_linear:
            self.lin12 = nn.Linear(width, width)
        self.lin2 = nn.Linear(width, outputs)

    def grouped_parameters(self) -> tuple[list, list]:
        """ The parameters of the restriction maps, then the others, which
        the official recipe decays at different rates. """
        sheaf = list(self.restrictions.parameters())
        ids = set(map(id, sheaf))
        return sheaf, [p for p in self.parameters() if id(p) not in ids]

    def forward(self, x: torch.Tensor, inc: Incidence) -> torch.Tensor:
        """
        The log-probabilities of the classes ``(n_nodes, outputs)``.

        Parameters:
            x : The input features ``(n_nodes, inputs)``.
            inc : The incidences of the graph.
        """
        n, training = x.shape[0], self.training
        x = F.dropout(x, self.input_dropout, training)
        x = self.lin1(x)
        if self.use_act:
            x = F.elu(x)
        x = F.dropout(x, self.dropout, training)
        if self.second_linear:
            x = self.lin12(x)
        x = x.view(n, self.stalk, -1)
        x0 = x
        for layer in range(self.layers):
            features = F.dropout(
                x, self.dropout if layer else 0., training).reshape(n, -1)
            maps = self.restrictions[layer](features, inc)
            weights = self.weights[layer](features, inc) if self.weights \
                else None
            jitter = torch.empty(
                self.d, dtype=x.dtype, device=x.device).uniform_(
                -1e-3, 1e-3) \
                if self.kind == "general" and training else None
            node, edge = blocks(self.kind, maps, inc, weights, self.low,
                                self.high, jitter)
            x = F.dropout(x, self.dropout, training)
            if self.left:
                x = torch.einsum("ij,njc->nic", self.left[layer].weight, x)
            if self.right:
                x = self.right[layer](x)
            x = diffuse(x, node, edge, inc)
            if self.use_act:
                x = F.elu(x)
            x0 = (1 + torch.tanh(self.epsilons[layer])) * x0 - x
            x = x0
        return F.log_softmax(self.lin2(x.reshape(n, -1)), dim=1)
