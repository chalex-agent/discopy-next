# -*- coding: utf-8 -*-

"""
The free Markov category with a bang, i.e. a Markov category whose banged
objects contract and weaken by their copy and discard: the
:class:`Contraction` of ``!x`` is ``Copy(!x)`` and its :class:`Weakening` is
``Discard(!x)``, so the comonoid that linear logic puts on a banged object
is the one every object of a Markov category already has.

There is no default bang. The identity is a linear exponential comonad only
in the cartesian case, where every morphism is deterministic, i.e. commutes
with the copies, as the morphisms of a bang do: in a Markov category with
proper stochastic morphisms, ``!f = f`` would make every ``f`` copyable.
A bang of a semantic category is a choice of its own, e.g. that of a
representable Markov category :cite:p:`FritzEtAl23`, whose distribution
functor is right adjoint to the inclusion of the deterministic morphisms by
a symmetric monoidal adjunction (their Proposition 3.15), or the Fock
space of
:mod:`~discopy.optyx`, see the notebook :doc:`/notebooks/optyx/linear_logic`;
neither is built here.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Layer
    Diagram
    Box
    Function
    Copy
    Discard
    Permutation
    Swap
    Sum
    Bang
    Structural
    Dereliction
    Digging
    Exchange
    Laxator
    Functor

Example
-------
>>> x, y = Ty('x'), Ty('y')
>>> f = Box('f', x, y)
>>> assert Diagram.contraction(y) == Copy(y.bang())
>>> assert Diagram.weakening(y) == Discard(y.bang())
>>> twice = f.bang() >> Diagram.contraction(y)\\
...     >> Dereliction(y) @ Dereliction(y)
>>> assert twice.dom == x.bang() and twice.cod == y @ y
"""

from __future__ import annotations

from discopy import markov
from discopy.cat import factory
from discopy.linear import symmetric as swaps
# pylint: disable-next=unused-import
from discopy.linear.monoidal import BangOb  # noqa: F401
from discopy.utils import export


@factory
class Ty(markov.Ty, swaps.Ty):
    """
    A Markov linear type: applied to a function, a term of
    :mod:`~discopy.linear.symmetric`.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: f(a))
    >>> assert isinstance(term, swaps.Kappa) and term.eval() == f
    """


@factory
class Nat(markov.Nat, swaps.Nat, Ty):
    """
    A natural number ``n`` seen as a Markov linear type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.Nat, Ty.TermBase = Nat, swaps.Ty.TermBase


class Layer(markov.Layer, swaps.Layer):
    """ A Markov linear layer, with permutations as plumbing. """


@factory
class Diagram(markov.Diagram, swaps.Diagram):
    """
    A Markov linear diagram is a Markov diagram and a symmetric linear
    diagram, whose :meth:`contraction` and :meth:`weakening` are the copy and
    the discard of a banged object.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    Layer = Layer
    TermBase = swaps.Diagram.TermBase

    @classmethod
    def contraction(cls, x: Ty) -> Diagram:
        """
        The contraction ``!x -> !x @ !x`` is the copy of ``!x``.

        Parameters:
            x : The type whose bang is contracted.
        """
        return cls.copy(x.bang())

    @classmethod
    def weakening(cls, x: Ty) -> Diagram:
        """
        The weakening ``!x -> 1`` is the discard of ``!x``.

        Parameters:
            x : The type whose bang is weakened.
        """
        return cls.discard(x.bang())


Diagram.Function.register(Diagram.Permutation)

Id = Diagram.id

Bubble = Diagram.Box.from_args

export(__name__)
