# -*- coding: utf-8 -*-

"""
``discopy.neural`` interprets DisCoPy diagrams as neural networks:
:mod:`~discopy.neural.network` is the traced category of feedforward
networks, with lists of shapes :class:`Dims` as objects and layers as boxes,
compiling to a function on tensors that :mod:`~discopy.neural.torch` runs as
a PyTorch module and ``jax.jit`` takes as it is, and to its reverse
derivative, a lens whose ``put`` is backpropagation.
:mod:`~discopy.neural.boolean` has the boolean circuits among them, whose
reverse derivative over :math:`\\mathbb{Z}_2` learns their weights by
reverse derivative ascent.
:mod:`~discopy.neural.propagation` is the sum-product algorithm as such a
network with a trace, equal on a tree to the contraction of its tensors
once it has run for as many rounds as the radius of the tree.
:mod:`~discopy.neural.signature` says what a generator of a source category
promises: its legs grouped into orbits, the symmetry each orbit carries, and
the wirings drawn out of a family's combinatorics.

The rest is recursive message passing, the networks of *Tiny Recursive
Message Passing* (arXiv:2610.18649): :mod:`~discopy.neural.wiring` reads the
tables a network gathers along off a factor graph, and the blocks of a group
action off a wiring invariant under it; :mod:`~discopy.neural.cell` holds the
boxes, a site on every node and a Deep Sets unit on every factor;
:mod:`~discopy.neural.recursion` fires them in rounds, cycles and supervision
steps with a detached prefix; :mod:`~discopy.neural.lattice` and
:mod:`~discopy.neural.act` read them out by lattice deduction or by adaptive
computation time, each with its trainer; :mod:`~discopy.neural.train` holds
the optimiser, the schedule, the weight average and the per-sample clip;
:mod:`~discopy.neural.geometric` runs a network along the blocks of its
symmetry group rather than along its tables, and
:mod:`~discopy.neural.symmetrise` makes any network equivariant in
distribution by drawing a group element from an equivariant draw, such as
the Haar measure, and estimates its average by Monte Carlo.

:mod:`~discopy.neural.sheaf` is sheaf diffusion as message passing, the
discrete network of *Neural Sheaf Diffusion* (arXiv:2202.04579): every
incidence of a graph learns a restriction map, diagonal, orthogonal or
general, and a node receives its neighbours' stalks transported along them.

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    network
    boolean
    propagation
    signature
    torch
    wiring
    cell
    recursion
    lattice
    act
    train
    geometric
    symmetrise
    sheaf

Note
----
``import discopy.neural`` imports no tensor framework: networks are built,
composed and rewired without one, and so are wirings. The recursive
networks are PyTorch modules: import their modules by name.
"""

from discopy.neural import network, signature
from discopy.neural.network import Dim, Dims, Network
from discopy.neural.signature import (
    Orbit, Signature, Sym, from_incidence, from_relation)

__all__ = [
    "Dim", "Dims", "Network", "Orbit", "Signature", "Sym", "from_incidence",
    "from_relation", "network", "signature"]
