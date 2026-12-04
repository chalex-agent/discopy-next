# -*- coding: utf-8 -*-

"""
A feedforward network as a PyTorch module, and an equation between networks
as a loss.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Module
    Law

Example
-------
>>> import torch  # doctest: +EXTRA
>>> from discopy.neural.network import Box, Dim, Dims, Network
>>> x, h = Dims(4), Dims(8)
>>> layer = Box("layer", x, h, module=torch.nn.Linear(4, 8))
>>> relu = Box("relu", h, h, module=torch.nn.ReLU())
>>> head = Box("head", h, x, module=torch.nn.Linear(8, 4))
>>> add = Box("add", x @ x, x, module=torch.add)
>>> residual = Network.copy(x) >> (layer >> relu >> head) @ x >> add
>>> module = Module(residual)
>>> module(torch.ones(5, 4)).shape
torch.Size([5, 4])
>>> len(list(module.parameters()))
4

The weights of a parametric network are parameters of the module, one for
each leg of its parameter space, so that a weight copied to two layers is
one parameter:

>>> from discopy import para
>>> w = Dims(Dim(4, 4))
>>> cell = para.Markov[Network](x, x, param=w, inside=Box(
...     "cell", x @ w, x, module=lambda v, W: torch.tanh(v @ W)))
>>> tied = (cell >> cell).reparam(Network.copy(w))
>>> module = Module(tied, torch.eye(4))
>>> module(torch.ones(5, 4)).shape
torch.Size([5, 4])
>>> [tuple(weight.shape) for weight in module.parameters()]
[(4, 4)]
"""

from __future__ import annotations

import torch

from discopy import cat, para
from discopy.neural.network import Network
from discopy.utils import tuplify


class Module(torch.nn.Module):
    """
    A network as a PyTorch module: the modules of its boxes are its
    submodules, so that their parameters are its parameters, and ``forward``
    runs the network on one tensor per input leg, returning one per output
    leg.

    Parameters:
        network : The feedforward network to run, or a parametric one, i.e.
            a :class:`~discopy.para.Symmetric` over :class:`Network`.
        weights : The initial weights of a parametric network, one tensor
            per leg of its parameter space, each held as a parameter.

    Note
    ----
    A module shared by several boxes is registered once, so that the boxes
    share its weights. ``torch.compile``, ``copy.deepcopy`` and ``torch.save``
    take the module like any other, a copy running on its own parameters.
    """
    def __init__(self, network: Network | para.Symmetric,
                 *weights: torch.Tensor):
        super().__init__()
        self.network = network
        if len(weights) != len(getattr(network, "param", ())):
            raise ValueError(
                f"Expected one tensor per parameter leg, got {len(weights)}.")
        self.weights = torch.nn.ParameterList(weights)
        self.boxes = torch.nn.ModuleList({
            id(box.module): box.module for box in self.diagram.boxes
            if isinstance(box.module, torch.nn.Module)}.values())
        self.function = self.diagram.to_function(torch.Tensor)

    @property
    def diagram(self) -> Network:
        """ The network the module runs: the inside of a parametric one,
        from its inputs and its weights to its outputs. """
        if isinstance(self.network, para.Symmetric):
            return self.network.inside  # ty: ignore[invalid-return-type]
        return self.network

    def __getstate__(self):
        state = super().__getstate__()
        state.pop("function")
        return state

    def __setstate__(self, state):
        super().__setstate__(state)
        self.function = self.diagram.to_function(torch.Tensor)

    def forward(self, *tensors: torch.Tensor):
        return self.function(*tensors, *self.weights)


class Law(torch.nn.Module):
    """
    An equation between networks as a loss: the mean distance from the
    outputs of its first term to those of each other term on the same
    inputs, zero on a batch exactly when the equation holds on it. This is
    the path equivalence loss of *Learning Functors using Gradient Descent*
    (arXiv:2009.06837): a functor from a category presented by generators
    and equations into networks is learned by penalising each equation.

    Parameters:
        equation : An equation whose terms are networks with the same
            domain and codomain, or arrows that ``functor`` sends to such.
        functor : The functor sending the terms to networks, e.g. an
            architecture of a presented category, the identity if omitted.
        distance : The distance between two output tensors, averaged over
            the legs and the other terms, mean absolute error by default.

    Example
    -------
    CycleGAN is the free category on ``G : A -> B`` and ``F : B -> A``
    with ``G >> F = id(A)`` and ``F >> G = id(B)``. Sending ``G`` and ``F``
    to linear layers, the laws hold when the two are inverse:

    >>> from discopy import cat
    >>> from discopy.neural.network import Box, Dims
    >>> A, B = cat.Ob("A"), cat.Ob("B")
    >>> G, F = cat.Box("G", A, B), cat.Box("F", B, A)
    >>> g, f = torch.nn.Linear(2, 2), torch.nn.Linear(2, 2)
    >>> x = Dims(2)
    >>> H = cat.Functor(
    ...     ob_map={A: x, B: x},
    ...     ar_map={G: Box("G", x, x, module=g), F: Box("F", x, x, module=f)},
    ...     cod=Network)
    >>> law = Law(cat.Equation(G >> F, cat.Id(A), name="cycle_A"), H)
    >>> sorted(name for name, _ in law.named_parameters())
    ['terms.0.boxes.0.bias', 'terms.0.boxes.0.weight', \
'terms.0.boxes.1.bias', 'terms.0.boxes.1.weight']
    >>> with torch.no_grad():
    ...     f.weight.copy_(torch.linalg.inv(g.weight))
    ...     f.bias.copy_(-f.weight @ g.bias)  # doctest: +ELLIPSIS
    Parameter...
    >>> assert law(torch.randn(5, 2)) < 1e-5

    The law takes the name of its equation, which labels its loss, e.g. in
    a log of each law's loss:

    >>> law  # doctest: +ELLIPSIS
    Law(
      name='cycle_A'
      (terms): ModuleList(...)
    )
    >>> {law.name: bool(law(torch.randn(5, 2)) < 1e-5)}
    {'cycle_A': True}

    Terms that do not share their domain and codomain are no equation:

    >>> Law(cat.Equation(Box("h", x, Dims(3)), Network.id(x)))
    Traceback (most recent call last):
    ...
    ValueError: Expected terms with one domain and codomain, got \
Dims(Dim(2)) -> Dims(Dim(3)), Dims(Dim(2)) -> Dims(Dim(2)).

    Nor is one term, nor terms with no outputs to compare:

    >>> Law(cat.Equation(Network.id(x)))
    Traceback (most recent call last):
    ...
    ValueError: Expected two terms or more with a codomain, got 1 to \
Dims(Dim(2)).
    """
    def __init__(self, equation: cat.Equation, functor=None,
                 distance=torch.nn.functional.l1_loss):
        super().__init__()
        terms = [term if functor is None else functor(term)
                 for term in equation.terms]
        if len(terms) < 2 or not terms[0].cod:
            raise ValueError(
                "Expected two terms or more with a codomain, got "
                f"{len(terms)} to {terms[0].cod if terms else None}.")
        if any((term.dom, term.cod) != (terms[0].dom, terms[0].cod)
               for term in terms):
            raise ValueError(
                "Expected terms with one domain and codomain, got "
                + ", ".join(f"{term.dom} -> {term.cod}" for term in terms)
                + ".")
        self.terms = torch.nn.ModuleList(map(Module, terms))
        self.distance, self.name = distance, equation.name

    def extra_repr(self) -> str:
        """
        The name of the law, which :class:`torch.nn.Module` shows in its
        representation, nothing when it is ``None``.

        >>> from discopy.neural.network import Dims
        >>> f = Network.id(Dims(2))
        >>> Law(cat.Equation(f, f, name="e")).extra_repr()
        "name='e'"
        >>> Law(cat.Equation(f, f)).extra_repr()
        ''
        """
        return "" if self.name is None else f"name={self.name!r}"

    def forward(self, *tensors: torch.Tensor) -> torch.Tensor:
        first, *others = (tuplify(term(*tensors)) for term in self.terms)
        return torch.stack([
            self.distance(output, expected)
            for outputs in others
            for output, expected in zip(outputs, first)]).mean()
