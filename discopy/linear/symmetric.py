# -*- coding: utf-8 -*-

"""
The free symmetric linear category, i.e. a symmetric monoidal category with
a bang, see :mod:`~discopy.linear.monoidal`: the :class:`Exchange` that makes
a banged object central is the swap by default, as a symmetric category is
balanced with the trivial twist.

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
    Permutation
    Swap
    Sum
    Bang
    Structural
    Dereliction
    Digging
    Contraction
    Weakening
    Exchange
    Laxator
    Functor
    TermBase
    Variable
    Constant
    Application
    Kappa
    Let

Example
-------
The translation of ``lambda x, y: (y, x)`` with ``x`` banged swaps it.

>>> x, y = Ty('x'), Ty('y')
>>> assert Diagram.wiring([1, 0], x.bang() @ y) == Swap(x.bang(), y)
>>> assert Diagram.exchange(x, y, is_dagger=True) == Swap(y, x.bang())

A category overriding :meth:`Diagram.exchange` keeps its own, e.g. the free
one with an :class:`Exchange` box of its own, which a functor sends to the
swap of its codomain.

>>> f = Box('f', x, y)
>>> F = Functor({x: x, y: y}, {f: f})
>>> assert F(Exchange(x, y)) == Swap(x.bang(), y)
"""

from __future__ import annotations

from discopy import messages, symmetric
from discopy.cat import factory
from discopy.linear import monoidal as planar
from discopy.utils import export


class Layer(symmetric.Layer):
    """ A symmetric linear layer, with permutations as plumbing. """


@factory
class Diagram(planar.Diagram, symmetric.Diagram):
    """
    A symmetric linear diagram is a linear diagram and a symmetric diagram,
    whose :meth:`exchange` is the swap.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    Layer = Layer

    @classmethod
    def exchange(
            cls, x: symmetric.Ty, y: symmetric.Ty, is_dagger: bool = False
    ) -> Diagram:
        """
        The exchange ``!x @ y -> y @ !x`` is the swap, and its dagger the
        swap back.

        Parameters:
            x : The type that is banged.
            y : The type it is exchanged with.
            is_dagger : Whether to exchange ``y @ !x -> !x @ y`` instead.
        """
        return cls.swap(y, x.bang()) if is_dagger else cls.swap(x.bang(), y)

    @classmethod
    def crossing(cls, left: symmetric.Ty, right: symmetric.Ty) -> Diagram:
        """
        Any two wires cross by the swap, so that :meth:`wiring` permutes
        wires that are not banged too, and copies and discards only the
        banged ones.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert Diagram.wiring([1, 0], x @ y) == Swap(x, y)
        >>> Diagram.wiring([0, 0], x @ y)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: x @ y is not banged: ...
        """
        return cls.swap(left, right)


class TermBase(planar.TermBase, symmetric.TermBase):
    """
    A term of a symmetric linear category, i.e. of the linear kappa
    calculus with a bang: a :class:`symmetric.TermBase
    <discopy.symmetric.TermBase>` where a :class:`Kappa` binds its variables
    in any order, and a :class:`linear.monoidal.TermBase
    <discopy.linear.monoidal.TermBase>` where only a banged variable is
    copied or discarded.

    Example
    -------
    >>> x, y, z = map(Ty, "xyz")
    >>> f = Box('f', y @ x, z)
    >>> assert (x @ y)(lambda a, b: f(b, a)).eval() == Swap(x, y) >> f
    >>> g = Box('g', x.bang() @ y @ x.bang(), z)
    >>> assert (y @ x.bang())(lambda b, a: g(a, b, a)).eval()\\
    ...     == Swap(y, x.bang()) >> Contraction(x) @ y\\
    ...     >> x.bang() @ Swap(x.bang(), y) >> g
    >>> (x @ y)(lambda a, b: Box('h', y @ x @ y, z)(b, a, b))
    Traceback (most recent call last):
    ...
    ValueError: Expected banged variables to share, got b.
    >>> (x @ y)(lambda a, b: Box('h', y, z)(b))
    Traceback (most recent call last):
    ...
    ValueError: Expected distinct variables to bind in h(b), each free in it \
or banged, got a, b.

    A statement may use its variables in any order:

    >>> from discopy.monoidal import let
    >>> k, h = Box('k', x, y @ x), Box('h', x @ y, x)
    >>> term = let(k(Variable('a', x)), lambda b, c: h(c, b))
    >>> assert isinstance(term, Let) and term.eval() == k >> Swap(y, x) >> h
    """
    arrow = Diagram


@TermBase.extend
class Kappa(  # ty: ignore[inconsistent-mro]
        TermBase, symmetric.Kappa, planar.Kappa):
    """
    The abstraction of some ``variables`` of the ``body``, in any order and
    from anywhere in its context, as in a symmetric category, where a
    banged variable the body does not use is discarded by
    :class:`Weakening`.

    Parameters:
        variables : The variables to bind, in the order of the stack.
        body : The term in which they are bound.
        offset : The number of free variables left of the stack, needed
            when nothing says where it is: no stack in the body, which uses
            none of the variables.
    """
    above, unbound = None, messages.NOT_FREE_OR_BANGED


Id = Diagram.id
Diagram.TermBase = Diagram.ob.TermBase = TermBase

Bubble = Diagram.Box.from_args


export(__name__)
