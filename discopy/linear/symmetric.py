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

>>> x, y = Ty("x"), Ty("y")
>>> assert Diagram.wiring([1, 0], x.bang() @ y) == Swap(x.bang(), y)
>>> assert Diagram.exchange(x, y, is_dagger=True) == Swap(y, x.bang())

A category overriding :meth:`Diagram.exchange` keeps its own, e.g. the free
one with an :class:`Exchange` box of its own, which a functor sends to the
swap of its codomain.

>>> f = Box("f", x, y)
>>> F = Functor({x: x, y: y}, {f: f})
>>> assert F(Exchange(x, y)) == Swap(x.bang(), y)
"""

from __future__ import annotations

from discopy.utils import BinaryBoxConstructor
from discopy import messages, symmetric
from discopy.cat import factory
from discopy.linear import monoidal as planar
# pylint: disable-next=unused-import
from discopy.linear.monoidal import BangOb  # noqa: F401


@factory
class Ty(planar.Ty, symmetric.Ty):
    """
    A symmetric linear type: applied to a function, a term of this
    module.

    Example
    -------
    >>> x = Ty("x")
    >>> f = Box("f", x, x)
    >>> term = x(lambda a: f(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(symmetric.Nat, Ty):
    """
    A natural number ``n`` seen as a symmetric linear type of length
    ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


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
    ob = Ty
    layer_factory = Layer

    @classmethod
    def exchange(cls, x: Ty, y: Ty, is_dagger: bool = False) -> Diagram:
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
    def crossing(cls, left: Ty, right: Ty) -> Diagram:
        """
        Any two wires cross by the swap, so that :meth:`wiring` permutes
        wires that are not banged too, and copies and discards only the
        banged ones.

        >>> x, y = Ty("x"), Ty("y")
        >>> assert Diagram.wiring([1, 0], x @ y) == Swap(x, y)
        >>> Diagram.wiring([0, 0], x @ y)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: x @ y is not banged: ...
        """
        return cls.swap(left, right)


class Box(planar.Box, symmetric.Box, Diagram):
    """
    A symmetric linear box is a linear box and a symmetric box.

    Parameters:
        name (str) : The name of the box.
        dom (Ty) : The domain of the box, i.e. its input.
        cod (Ty) : The codomain of the box, i.e. its output.
    """


class Permutation(symmetric.Permutation, Box):
    """ A permutation in a symmetric linear diagram. """


class Swap(Permutation, symmetric.Swap, BinaryBoxConstructor, Box):
    """ A swap in a symmetric linear diagram. """


class Sum(planar.Sum, symmetric.Sum, Box):
    """ A sum of symmetric linear diagrams. """


class Bang(planar.Bang, Box):
    """
    The bang of a symmetric linear diagram, see
    :class:`~discopy.linear.monoidal.Bang`.
    """


class Structural(planar.Structural, Box):
    """ A structural box of a symmetric linear category. """


class Dereliction(planar.Dereliction, Structural):
    """
    The dereliction ``!x -> x``, see
    :class:`~discopy.linear.monoidal.Dereliction`.
    """


class Digging(planar.Digging, Structural):
    """
    The digging ``!x -> !!x``, see
    :class:`~discopy.linear.monoidal.Digging`.
    """


class Contraction(planar.Contraction, Structural):
    """
    The contraction ``!x -> !x @ !x``, see
    :class:`~discopy.linear.monoidal.Contraction`.
    """


class Weakening(planar.Weakening, Structural):
    """
    The weakening ``!x -> 1``, see
    :class:`~discopy.linear.monoidal.Weakening`.
    """


class Exchange(planar.Exchange, Structural):
    """
    The exchange ``!x @ y -> y @ !x`` as a box, see
    :class:`~discopy.linear.monoidal.Exchange`: :meth:`Diagram.exchange` is
    the swap rather than this box.
    """


class Laxator(planar.Laxator, Structural):
    """
    The laxator ``!x @ !y -> !(x @ y)``, see
    :class:`~discopy.linear.monoidal.Laxator`.
    """


class Functor(planar.Functor, symmetric.Functor):
    """
    A symmetric linear functor is a linear functor and a symmetric functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) : Map from atomic :class:`Ty` to
            :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain, :code:`Diagram` by default.
    """
    dom = cod = Diagram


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
    >>> f = Box("f", y @ x, z)
    >>> assert (x @ y)(lambda a, b: f(b, a)).eval() == Swap(x, y) >> f
    >>> g = Box("g", x.bang() @ y @ x.bang(), z)
    >>> assert (y @ x.bang())(lambda b, a: g(a, b, a)).eval()\\
    ...     == Swap(y, x.bang()) >> Contraction(x) @ y\\
    ...     >> x.bang() @ Swap(x.bang(), y) >> g
    >>> (x @ y)(lambda a, b: Box("h", y @ x @ y, z)(b, a, b))
    Traceback (most recent call last):
    ...
    ValueError: Expected banged variables to share, got b.
    >>> (x @ y)(lambda a, b: Box("h", y, z)(b))
    Traceback (most recent call last):
    ...
    ValueError: Expected distinct variables to bind in h(b), each free in it \
or banged, got a, b.
    """


class Variable(TermBase, planar.Variable, symmetric.Variable):
    """
    A variable with a name and a type of one wire, an identity diagram.

    Parameters:
        name : The name of the variable.
        cod : The type of the variable.
    """


class Constant(TermBase, planar.Constant, symmetric.Constant):
    """
    A box as a term, with its domain as stack.

    Parameters:
        box : The box.
    """


class Application(TermBase, planar.Application, symmetric.Application):
    """
    The application of a term to an argument with no stack, which shares
    their banged variables, see :class:`~discopy.linear.monoidal.Application`.

    Parameters:
        func : The term that is applied.
        arg : The argument, a term with no stack.
    """


class Kappa(TermBase, symmetric.Kappa, planar.Kappa):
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


class Let(Application, planar.Let, symmetric.Let):
    """
    The statement ``let x = c in e`` of a symmetric linear category, see
    :class:`~discopy.linear.monoidal.Let`.

    Parameters:
        func : The kappa of the variables over the body.
        arg : The expression.

    Example
    -------
    >>> from discopy.monoidal import let
    >>> x, y = Ty("x"), Ty("y")
    >>> k, h = Box("k", x, y @ x), Box("h", x @ y, x)
    >>> term = let(Constant(k)(Variable("a", x)),
    ...            lambda b, c: Constant(h)(c, b))
    >>> assert isinstance(term, Let)
    >>> assert term.eval() == k >> Swap(y, x) >> h
    """


Id = Diagram.id
Diagram.box_factory = Box
Diagram.sum_factory = Sum
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.bang_factory = Bang
Diagram.dereliction_factory = Dereliction
Diagram.digging_factory = Digging
Diagram.contraction_factory = Contraction
Diagram.weakening_factory = Weakening
Diagram.exchange_factory = Exchange
Diagram.laxator_factory = Laxator
Diagram.functor_factory = Functor
TermBase.functor = Functor.id(Diagram)
TermBase.variable_factory, TermBase.constant_factory = Variable, Constant
TermBase.application_factory, TermBase.kappa_factory = Application, Kappa
TermBase.let_factory = Let
Diagram.term_factory = Ty.term_factory = TermBase

Bubble = Box.from_args
