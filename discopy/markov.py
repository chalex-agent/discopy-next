# -*- coding: utf-8 -*-

"""
The free Markov category, i.e. a symmetric category with a supply of
commutative comonoids, see :cite:t:`FritzLiang23`. Discard is not natural on
these diagrams (``f >> Discard(y)`` and ``Discard(x)`` are not equal), so they
form what Fritz and Liang call the free gs-monoidal category rather than a
semicartesian one.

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
    Cofunction
    Swap
    Permutation
    Copy
    Discard
    Sum
    Functor
    Equation
    TermBase
    Variable
    Constant
    Application
    Kappa
    Let
    Sampler


Terms
-----

A diagram with copies and discards and exactly one output reads as a term
of the kappa calculus where a variable occurs any number of times, see
:class:`TermBase`: twice for a copy, not at all for a discard. Neither is
assumed natural, so a box that is copied or discarded keeps its ``let``.

>>> x, y = Ty("x"), Ty("y")
>>> diagram = Copy(x) @ Discard(y) >> Box("f", x @ x, x)
>>> print(diagram.to_term())
(x @ y)(lambda x0, x1: f(x0, x0))
>>> assert Equation(diagram.to_term().eval(), diagram)

Axioms
------

>>> x = Ty("x")

>>> copy, delete = Copy(x), Copy(x, n=0)

Cocommutative comonoid
======================

>>> counitality = Equation(copy >> delete @ x, Id(x), copy >> x @ delete)
>>> coassociativity = Equation(copy >> copy @ x, copy >> x @ copy)
>>> cocommutativity = Equation(copy >> Swap(x, x), copy)
>>> assert counitality and coassociativity and cocommutativity
>>> Equation(counitality, coassociativity, cocommutativity, symbol="").draw(
...     doctest="docs/_static/frobenius/comonoid.svg")

.. image:: /_static/frobenius/comonoid.svg
    :align: center

Coherence
=========

>>> assert Equation(Diagram.copy(x @ x, n=0), delete @ delete)
>>> assert Equation(Diagram.copy(x @ x),
...     copy @ copy >> x @ Swap(x, x) @ x)

Note
----
A Markov :class:`Equation` is checked by translation to hypergraph, where
copy boxes become spiders, while ``==`` is equality on the nose. Copy boxes
cannot be composed with the merge boxes of :mod:`~discopy.comarkov`: the two
meet only in :mod:`~discopy.frobenius`, where both are spiders and satisfy
the Frobenius axioms.
"""

from __future__ import annotations

from collections.abc import Sized
from dataclasses import dataclass
from inspect import Parameter, Signature, signature
from operator import index
from typing import ClassVar, Self

from discopy import cat, symmetric, monoidal, cmap, hypergraph, messages
from discopy.abc import (
    ComarkovCategory, DaggerCategory, DaggerMonoidalCategory, MarkovCategory)
from discopy.testable import FUEL, Equation as AbstractEquation, axiom
from discopy.cat import factory
from discopy.monoidal import (  # noqa: F401  pylint: disable=unused-import
    Wire, let)
from discopy.python import finset
from discopy.utils import (
    BinaryBoxConstructor, AxiomError, assert_isatomic, assert_iscomposable,
    deprecated_alias, factory_key, factory_name, from_tree)


@factory
class Ty(symmetric.Ty):
    """
    A markov type: applied to a function, a term of this module.

    Example
    -------
    >>> x = Ty("x")
    >>> f = Box("f", x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(symmetric.Nat, Ty):
    """
    A natural number ``n`` seen as a markov type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


class Layer(symmetric.Layer):
    """
    A tensor product of generators and non-empty plumbing, where plumbing is
    a type when it is the identity and a :class:`Cofunction` otherwise, i.e.
    copies, discards and permutations.

    Plumbing components are coalesced, so that the layer alternates between
    cofunctions and generators, which can be consecutive.

    Parameters:
        inside : Generators and plumbing, with at least one generator or one
                 cofunction other than the identity.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> f = Box("f", x, y)
    >>> assert Layer(Copy(x), y, f, Discard(y)).boxes_or_types == (
    ...     Cofunction(x @ y, [0, 0, 1]), f, Discard(y))
    """


@factory
class Diagram(symmetric.Diagram, MarkovCategory):
    """
    A Markov diagram is a symmetric diagram with :class:`Copy` boxes.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (monoidal.Ty) : The domain of the diagram, i.e. its input.
        cod (monoidal.Ty) : The codomain of the diagram, i.e. its output.

    Note
    ----
    We can create arbitrary Markov diagrams with the standard notation for
    Python functions.

    >>> x = Ty("x")
    >>> f = Box("f", x, x)

    >>> copy_then_apply = Diagram.from_callable(x, x @ x)(
    ...     lambda x: (f(x), f(x)))

    >>> @Diagram.from_callable(x, x @ x)
    ... def apply_then_copy(x):
    ...     y = f(x)
    ...     return y, y

    >>> Equation(copy_then_apply, apply_then_copy, symbol="$\\\\neq$").draw(
    ...     doctest="docs/_static/markov/copy_and_apply.svg")

    .. image:: /_static/markov/copy_and_apply.svg

    See :mod:`~discopy.feedback.markov` for the syntax of streams.
    """
    ob = Ty
    copy_factory: ClassVar[type["Copy"]]
    discard_factory: ClassVar[type["Discard"]]
    cofunction_factory: ClassVar[type["Cofunction"]]
    layer_factory = Layer

    dagger_involution = DaggerCategory.dagger_involution.failing(
        messages.MARKOV_HAS_NO_DAGGER)
    dagger_contravariance = DaggerCategory.dagger_contravariance.failing(
        messages.MARKOV_HAS_NO_DAGGER)
    dagger_monoidality = DaggerMonoidalCategory.dagger_monoidality.failing(
        messages.MARKOV_HAS_NO_DAGGER)

    @classmethod
    def quotient_strategy(cls, *, dom=None, cod=None, fuel=FUEL):
        """
        Sample Markov diagrams through their quotient: a hypergraph drawn
        by :meth:`~discopy.hypergraph.Hypergraph.strategy` with at most
        ``fuel + 1`` boxes, besides the one balancing box that may close its
        boundary, and the spiders that the category supports, i.e.
        copies and discards here and every spider in a hypergraph category,
        downgraded with :meth:`~discopy.hypergraph.Hypergraph.to_diagram`.
        """
        category = hypergraph.Hypergraph[cls]  # ty: ignore[invalid-type-form]
        return category.strategy(
            dom=dom, cod=cod, max_leaves=fuel + 1).map(
                lambda graph: graph.to_diagram())

    @classmethod
    def spider_factory(cls, n_legs_in, n_legs_out, typ, phase=None):
        """
        The spiders of a Markov category: the copies, with one leg in, see
        :meth:`~discopy.feedback.markov.Diagram.spider_factory` for those with
        none.

        >>> x = Ty("x")
        >>> assert Diagram.spider_factory(1, 2, x) == Copy(x)
        """
        if phase is not None or n_legs_in != 1:
            raise ValueError(messages.NO_SUCH_SPIDER.format(
                factory_name(cls), "copies"))
        return cls.copy_factory(typ, n_legs_out)

    @classmethod
    def copy(cls, x: monoidal.Ty, n=2) -> Diagram:
        """
        Make :code:`n` copies of a given type :code:`x`.

        Parameters:
            x : The type to copy.
            n : The number of copies.

        Note
        ----
        A category with native cofunctions copies a type as one
        :class:`Cofunction`.

        >>> x, y = Ty("x"), Ty("y")
        >>> assert Diagram.copy(x @ y) == Cofunction(x @ y, [0, 1, 0, 1])
        """
        if cls.cofunction_factory.ar is cls:
            return cls.from_cofunction(
                finset.Function.merge(len(x), n), x)
        from discopy import frobenius
        return frobenius.Diagram.spiders.__func__(
            cls, 1, n, x)  # ty: ignore[invalid-argument-type]

    @classmethod
    def discard(cls, x: monoidal.Ty) -> Diagram:
        """
        The discard of a type :code:`x`, i.e. no copy of it at all.

        Parameters:
            x : The type to discard.
        """
        return cls.copy(x, 0)

    map_agreement = monoidal.Diagram.map_agreement.failing(
        messages.MAP_HAS_NO_SPIDERS)
    str_transparency = monoidal.Diagram.str_transparency.failing(
        messages.STR_SPLITS_LAYERS)

    @classmethod
    def from_cofunction(cls, cofunc, dom: monoidal.Ty) -> Diagram:
        """
        A native :class:`Cofunction` box when the category has a matching
        cofunction factory, its decomposition by
        :meth:`~discopy.abc.MarkovCategory.cofunction` otherwise. A bijection
        becomes :meth:`from_permutation`, the identity the identity diagram.

        Parameters:
            cofunc : The input each output reads, as a list or a
                   :class:`finset.Cofunction`.
            dom : The type to copy, discard and permute.

        Example
        -------
        >>> x, y = Ty("x"), Ty("y")
        >>> assert Diagram.from_cofunction([1, 0, 0], x @ y)\\
        ...     == Cofunction(x @ y, [1, 0, 0])
        >>> assert Diagram.from_cofunction([0, 1], x @ y) == Id(x @ y)
        """
        cofunc = list(cofunc)
        if sorted(cofunc) == list(range(len(dom))):
            return cls.from_permutation(
                cofunc, dom)  # ty: ignore[invalid-return-type]
        if cls.cofunction_factory.ar is cls:
            return cls.cofunction_factory(dom, cofunc)
        return super().from_cofunction(cofunc, dom)

    @property
    def is_deterministic(self) -> bool:
        """
        Whether copying commutes with the diagram, i.e. its boxes are
        deterministic, see :class:`Box`.

        >>> x = Ty("x")
        >>> sample = Box("sample", x, x, is_deterministic=False)
        >>> assert Copy(x).is_deterministic
        >>> assert not (Copy(x) >> sample @ x).is_deterministic
        """
        return all(box.is_deterministic for box in self.boxes)

    @property
    def is_affine(self) -> bool:
        """
        Whether discarding commutes with the diagram, i.e. its boxes are
        affine, see :class:`Box`.

        >>> x = Ty("x")
        >>> condition = Box("condition", x, Ty(), is_affine=False)
        >>> assert Copy(x).is_affine
        >>> assert not (Copy(x) >> condition @ x).is_affine
        """
        return all(box.is_affine for box in self.boxes)

    @property
    def is_cartesian(self) -> bool:
        """
        Whether the diagram is deterministic and affine, i.e. a total
        function: copying and discarding both commute with it.
        """
        return self.is_deterministic and self.is_affine


class Box(symmetric.Box, Diagram):
    """
    A Markov box is a symmetric box in a Markov diagram, a total function
    unless it says otherwise.

    A box ``f`` is deterministic when ``f >> copy == copy >> f @ f`` and
    affine when ``f >> discard == discard``, e.g. a sample is affine but not
    deterministic, a condition deterministic but not affine. A deterministic
    box that is not affine is a hard constraint, i.e. a partial function: a
    weight ``w`` copied is ``w * w``, so it is zero or one, and a soft score
    is not deterministic. Both flags are attributes of each box rather than
    of its class, as an identity or a swap is a total function whatever its
    class, and they are part of its equality. They are declared of the box
    as ``deterministic`` and ``affine`` and hold of it but not of its dagger,
    as the converse of a total function need not be one, so that the dagger
    of a dagger is the box again.

    Parameters:
        name (str) : The name of the box.
        dom (monoidal.Ty) : The domain of the box, i.e. its input.
        cod (monoidal.Ty) : The codomain of the box, i.e. its output.
        is_deterministic : Whether copying commutes with the box.
        is_affine : Whether discarding commutes with the box.

    Example
    -------
    >>> p, x = Ty("p"), Ty("x")
    >>> sample = Box("sample", p, x, is_deterministic=False)
    >>> assert sample != Box("sample", p, x)
    >>> sample
    markov.Box('sample', markov.Ty(monoidal.Wire('p')), \
markov.Ty(monoidal.Wire('x')), is_deterministic=False)
    >>> assert not sample.dagger().dagger().is_deterministic

    >>> f = Box("f", p, x)
    >>> assert f.is_cartesian and not f.dagger().is_cartesian
    >>> assert f.dagger().dagger() == f and f.dagger().deterministic
    """
    serialised_attrs = symmetric.Box.serialised_attrs + (
        "is_deterministic", "is_affine")
    deterministic = affine = True

    def __init__(self, *args, is_deterministic=True, is_affine=True,
                 **params):
        self.deterministic, self.affine = is_deterministic, is_affine
        super().__init__(*args, **params)

    @property
    def is_deterministic(self) -> bool:
        """
        Whether the box is declared deterministic and is no dagger: setting it
        declares it, as the constructor does.
        """
        return self.deterministic and not self.is_dagger

    @is_deterministic.setter
    def is_deterministic(self, value: bool):
        self.deterministic = value

    @property
    def is_affine(self) -> bool:
        """
        Whether the box is declared affine and is no dagger: setting it
        declares it, as the constructor does.
        """
        return self.affine and not self.is_dagger

    @is_affine.setter
    def is_affine(self, value: bool):
        self.affine = value

    def flags(self) -> dict[str, bool]:
        """
        The flags declared of the box that differ from those of a total
        function, by name, as :meth:`__repr__` and :meth:`to_tree` write them
        down.
        """
        return {name: False for name, value in [
            ("is_deterministic", self.deterministic),
            ("is_affine", self.affine)] if not value}

    def __repr__(self):
        flags = "".join(f", {name}=False" for name in self.flags())
        if self.is_dagger or not flags:
            return super().__repr__()
        return super().__repr__()[:-1] + flags + ")"

    def setoid(self):
        """
        Markov boxes are equal when they are equal as :class:`cat.Box` and
        their flags are equal too.
        """
        return super().setoid() + (self.deterministic, self.affine)

    def flagged(self, other: Box) -> Box:
        """
        Give a box built from this one the flags declared of this one, as the
        rotations of a :class:`~discopy.frobenius.Box` do.
        """
        other.deterministic, other.affine = self.deterministic, self.affine
        return other

    def rebuild(self, **changes) -> Box:
        """
        Rebuild a box with the flags declared of it, when its constructor
        takes them, else with those it computes, e.g. from its terms.

        >>> from sympy.abc import phi  # doctest: +EXTRA
        >>> x = Ty("x")
        >>> sample = Box("sample", x, x, data=phi, is_deterministic=False)
        >>> assert not sample.subs(phi, 1).is_deterministic
        >>> assert not sample.lambdify(phi)(1).is_deterministic
        >>> assert sample.rebuild(is_deterministic=True).is_deterministic
        >>> f = Box("f", x, x)
        >>> assert not Sum((f, )).rebuild(terms=(f, f)).is_deterministic
        """
        declared = {"is_deterministic": self.deterministic,
                    "is_affine": self.affine}
        return super().rebuild(**{
            name: value for name, value in declared.items()
            if name in self.serialised_attrs} | changes)

    def to_tree(self) -> dict:
        """
        Serialise a box, with the flags it does not have.

        >>> from discopy.utils import dumps, loads
        >>> box = Box("condition", Ty("x"), Ty(), is_affine=False)
        >>> assert loads(dumps(box)) == box
        """
        return {**super().to_tree(), **self.flags()}

    @classmethod
    def from_tree(cls, tree: dict):
        result = super().from_tree(tree)
        for name in ("is_deterministic", "is_affine"):
            if name in tree:
                setattr(result, name.removeprefix("is_"), tree[name])
        return result


class Cofunction(Box):
    """
    A cofunction between finite sets as plumbing: output ``i`` is a copy of
    input ``cofunc[i]``, i.e. ``cod[i] == dom[cofunc[i]]``. In a Markov
    category plumbing is a cofunction: the list is a function from outputs
    to inputs, read backwards. An input that no output reads is discarded,
    one that several outputs read is copied, so that a cofunction holds a
    :class:`finset.Cofunction <discopy.python.finset.Cofunction>`, an arrow
    of the free Markov category on one object, i.e. of the opposite of the
    category of finite sets and functions.

    It is the formal reverse of :class:`~discopy.comarkov.Function` with the
    same arguments, which is its dagger in a category that is both. A
    :class:`Layer` stores it as plumbing rather than as a generator. A
    bijection constructs a :class:`Permutation`, a cofunction on one wire a
    :class:`Copy` or a :class:`Discard`, and the identity cofunction is the
    identity diagram, see :meth:`Diagram.from_cofunction`.

    Parameters:
        dom : The domain, i.e. the wires to copy, discard and permute.
        cofunc : The input each output reads, as a list or the
                 :class:`finset.Cofunction
                 <discopy.python.finset.Cofunction>` it reads backwards.

    Examples
    --------
    >>> x, y = Ty("x"), Ty("y")
    >>> f = Cofunction(x @ y, [1, 0, 0])
    >>> assert f.cod == y @ x @ x
    >>> assert Equation(f, Swap(x, y) >> y @ Copy(x))
    >>> assert Cofunction(x, [0, 0]) == Copy(x)
    >>> assert Cofunction(x, []) == Discard(x)
    >>> assert Cofunction(x @ y, [1, 0]) == Swap(x, y)

    Tensoring cofunctions gives one cofunction, as tensoring permutations
    does:

    >>> assert Copy(x) @ Discard(y) == Cofunction(x @ y, [0, 0])
    >>> assert x @ Copy(y) == Cofunction(x @ y, [0, 1, 1])

    A cofunction is drawn as the copies of each input, then the permutation
    of the copies.

    >>> f.draw(doctest="docs/_static/markov/cofunction.svg")

    .. image:: /_static/markov/cofunction.svg
        :align: center
    """
    serialised_attrs = ("dom", "cofunc")

    def __new__(cls, dom: monoidal.Ty | None = None, cofunc=None):
        if dom is None or cls is not cls.ar.cofunction_factory:
            return super().__new__(cls)
        cofunc = list(getattr(  # ty: ignore[invalid-argument-type]
            cofunc, "inside", cofunc))
        if sorted(cofunc) == list(range(len(dom))):
            return cls.ar.permutation_factory(dom, cofunc)
        if len(dom) == 1 and not any(cofunc):
            return cls.ar.copy_factory(dom, len(cofunc))
        return super().__new__(cls)

    def __init__(self, dom: monoidal.Ty, cofunc):
        cofunc = list(getattr(cofunc, "inside", cofunc))
        self.cofunc = finset.Cofunction(finset.Function(
            cofunc, finset.Nat(len(cofunc)), finset.Nat(len(dom))))
        cod = dom[:0].tensor(*(dom[i] for i in self.cofunc.inside))
        Box.__init__(
            self, f"Cofunction({list(self.cofunc.inside)})", dom, cod)

    def __getnewargs__(self):
        """
        The arguments of :meth:`__new__`, which a pickle reads.

        >>> x, y = map(Ty, "xy")
        >>> f = Cofunction(x @ y, [1, 0, 0])
        >>> assert Cofunction(*f.__getnewargs__()) == f
        """
        return self.dom, list(self.cofunc.inside)

    @property
    def is_identity(self) -> bool:
        """ Whether the underlying cofunction is the identity. """
        return list(self.cofunc.inside) == list(range(len(self.dom)))

    @property
    def size(self) -> int:
        """
        The number of copies and discards the cofunction fuses, i.e. of its
        inputs not read exactly once, so that a permutation counts zero.

        >>> x, y = Ty("x"), Ty("y")
        >>> assert Copy(x).size == Discard(x).size == 1
        >>> assert Cofunction(x @ y, [0, 0]).size == 2
        >>> assert Cofunction(x @ y, [1, 0, 0]).size == 1
        """
        counts, _ = self.cofunc.inside.factorise()
        return sum(n != 1 for n in counts)

    def setoid(self):
        if self.is_identity:
            return (), self.dom, self.cod
        return factory_key(type(self)), self.dom, tuple(self.cofunc.inside)

    def to_drawing(self):
        """ Draw the copies of each input, then the permutation. """
        from discopy.drawing import Drawing
        counts, perm = self.cofunc.inside.factorise()
        copies = Drawing.id().tensor(*(
            self.copy_factory(self.dom[j:j + 1], n).to_drawing() if n != 1
            else Drawing.id(self.dom[j:j + 1].to_drawing())
            for j, n in enumerate(counts)))
        return copies >> Drawing.permutation(perm, [
            self.dom[j:j + 1].to_drawing()
            for j, n in enumerate(counts) for _ in range(n)])

    def to_tree(self) -> dict:
        """
        Serialise a cofunction, see :func:`~discopy.utils.dumps`.

        >>> from discopy.utils import dumps, loads
        >>> x, y = Ty("x"), Ty("y")
        >>> assert loads(dumps(Cofunction(x @ y, [1, 0, 0])))\\
        ...     == Cofunction(x @ y, [1, 0, 0])
        """
        return dict(factory=factory_name(type(self)),
                    dom=self.dom.to_tree(), cofunc=list(self.cofunc.inside))

    @classmethod
    def from_tree(cls, tree: dict) -> Cofunction:
        return cls(from_tree(tree["dom"]), tree["cofunc"])

    def dagger(self) -> Diagram:
        """
        The function of the same list, when the category is also comarkov.

        >>> from discopy import closed
        >>> closed.markov.Copy(closed.markov.Ty("x")).dagger()
        Traceback (most recent call last):
            ...
        discopy.utils.AxiomError: Copy(x) has no dagger: \
closed.markov.Diagram is not a dagger category.
        """
        if not issubclass(self.ar, ComarkovCategory):
            raise AxiomError(messages.NOT_A_DAGGER.format(
                self, factory_name(self.ar)))
        return self.ar.function_factory(self.dom, list(self.cofunc.inside))

    def fuse(self, other: Cofunction) -> Diagram:
        """
        The composite with another cofunction as one cofunction, i.e. the
        identity diagram when it is the identity.

        Parameters:
            other : The cofunction to compose with.

        >>> x = Ty("x")
        >>> assert Copy(x).fuse(Discard(x) @ x) == Id(x)
        """
        assert_iscomposable(self, other)
        return self.ar.from_cofunction(
            (self.cofunc >> other.cofunc).inside, self.dom)

    def tensor(self, *others):
        """
        Tensoring plumbing with plumbing gives one wider cofunction: a run of
        cofunctions and types coalesces into the cofunction on the disjoint
        union of their underlying :class:`finset.Cofunction
        <discopy.python.finset.Cofunction>`, from which point the layers are
        those of an ordinary :meth:`~discopy.monoidal.Diagram.tensor`.

        >>> x, y = Ty("x"), Ty("y")
        >>> assert Copy(x).tensor(y, Discard(x))\\
        ...     == Cofunction(x @ y @ x, [0, 0, 1])
        """
        cofuncs, dom, plumbing = [self.cofunc], self.dom, 0
        while plumbing < len(others) and (
                isinstance(others[plumbing], monoidal.Ty)
                or isinstance(others[plumbing], Cofunction)
                and self.ar.layer_factory.is_plumbing_box(others[plumbing])
                or isinstance(others[plumbing], Diagram)
                and not others[plumbing].inside):
            other, plumbing = others[plumbing], plumbing + 1
            typ = other if isinstance(other, monoidal.Ty) else other.dom
            cofuncs.append(other.cofunc if isinstance(other, Cofunction)
                           else finset.Cofunction.id(len(typ)))
            dom = dom @ typ
        result = self if len(cofuncs) == 1 else self.ar.from_cofunction(
            cofuncs[0].tensor(*cofuncs[1:]).inside, dom)
        rest = others[plumbing:]
        return result if not rest else result.ar.tensor(result, *rest)

    def __rmatmul__(self, other):
        if not isinstance(other, monoidal.Ty):
            return super().__rmatmul__(other)
        cofunc = finset.Cofunction.id(len(other)).tensor(self.cofunc)
        return self.cofunction_factory(other @ self.dom, cofunc.inside)

    def __repr__(self):
        return f"{factory_name(type(self))}"\
            f"({self.dom!r}, {list(self.cofunc.inside)})"

    def __str__(self):
        return f"Cofunction({self.dom}, {list(self.cofunc.inside)})"


Layer.plumbing = (monoidal.Ty, Cofunction)


class Permutation(symmetric.Permutation, Box):
    """
    A permutation in a Markov category, i.e. a bijective :class:`Cofunction`,
    registered as a virtual subclass so that it keeps the constructor of
    :class:`~discopy.symmetric.Permutation`.

    Parameters:
        dom (monoidal.Ty) : The domain, i.e. the wires to permute.
        perm : The permutation as a :class:`finset.Permutation` or a list.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> assert isinstance(Swap(x, y), Cofunction)
    >>> assert Swap(x, y) @ Copy(x) == Cofunction(x @ y @ x, [1, 0, 2, 2])
    """
    cofunc = property(lambda self: finset.Cofunction(finset.Function(
        list(self.perm),
        finset.Nat(len(self.cod)), finset.Nat(len(self.dom)))))
    fuse, tensor = Cofunction.fuse, Cofunction.tensor


Cofunction.register(Permutation)


class Swap(Permutation, symmetric.Swap, BinaryBoxConstructor, Box):
    """
    Symmetric swap in a Markov diagram.

    Parameters:
        left (monoidal.Ty) : The type on the top left and bottom right.
        right (monoidal.Ty) : The type on the top right and bottom left.
    """


class Copy(Cofunction):
    """
    The copy of an atomic type :code:`x` some :code:`n` number of times,
    i.e. the :class:`Cofunction` on one wire that ``n`` outputs read.

    Parameters:
        x : The type to copy.
        n : The number of copies, or the cofunction ``[0] * n`` when a
            :class:`Cofunction` constructs or rebuilds it.
    """
    def __init__(self, x: monoidal.Ty, n: int = 2):
        assert_isatomic(x, monoidal.Ty)
        n = getattr(n, "inside", n)
        n = len(n) if isinstance(n, Sized) else index(n)
        if n < 0:
            raise ValueError(f"A copy count is non-negative, got n={n}.")
        name = f"Copy({x}" + ("" if n == 2 else f", {n}") + ")" if n\
            else f"Discard({x})"
        Box.__init__(self, name, dom=x, cod=x ** n,
                     draw_as_spider=True, color="black", drawing_name="")

    def __new__(cls, x: monoidal.Ty, n: int = 2):
        n = getattr(n, "inside", n)
        n = len(n) if isinstance(n, Sized) else index(n)
        return super().__new__(cls) if n else\
            cls.discard_factory.__new__(cls.discard_factory, x)

    def __getnewargs__(self):
        """
        The arguments of :meth:`__new__`, which a pickle needs.

        >>> from pickle import dumps, loads
        >>> x = Ty("x")
        >>> assert loads(dumps(Copy(x))) == Copy(x)
        >>> assert loads(dumps(Discard(x))) == Discard(x)
        """
        return self.dom, len(self.cod)

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate two or three copies of an atomic type.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        from hypothesis import strategies as st

        return st.builds(
            cls, cls.atomic_strategy(types), st.sampled_from((2, 3)))

    cofunc = property(lambda self: finset.Cofunction.copy(1, len(self.cod)))

    def to_drawing(self):
        return super(Cofunction, self).to_drawing()

    def to_tree(self) -> dict:
        return super(Cofunction, self).to_tree()

    def __repr__(self):
        return (
            factory_name(type(self)) + f"({repr(self.dom)}, {len(self.cod)})")

    def __str__(self):
        return self.name

    @classmethod
    def from_tree(cls, tree: dict) -> Copy:
        return cls(from_tree(tree["dom"]), len(from_tree(tree["cod"])))


class Discard(Copy):
    """
    The discard of an atomic type :code:`x`.

    Parameters:
        x : The type to discard.
    """
    def __init__(self, x: monoidal.Ty, n: int = 0):
        super().__init__(x, n)
        if self.cod:
            raise ValueError(
                f"A discard has no copies, got n={len(self.cod)}.")

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the discard of an atomic type.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        return cls.atomic_strategy(types).map(cls)


class Sum(symmetric.Sum, Box):
    """
    A markov sum is a symmetric sum and a markov box.

    Its flags are read off its terms: copying and discarding are linear, so
    that a sum is deterministic when it has at most one term and that term
    is, and affine when it has exactly one and that term is.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.

    Example
    -------
    >>> x = Ty("x")
    >>> f = Box("f", x, x)
    >>> assert Sum((f, )).is_cartesian and not (f + f).is_deterministic
    >>> zero = Sum((), x, x)
    >>> assert zero.is_deterministic and not zero.is_affine
    """
    def __init__(self, terms, dom=None, cod=None):
        super().__init__(terms, dom, cod)
        self.deterministic = len(self.terms) < 2 and all(
            term.is_deterministic for term in self.terms)
        self.affine = len(self.terms) == 1 and self.terms[0].is_affine


class Functor(symmetric.Functor):
    """
    A Markov functor is a symmetric functor that preserves copies.

    Parameters:
        ob_map (Mapping[monoidal.Ty, monoidal.Ty]) :
            Map from :class:`monoidal.Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) :
            The codomain, :code:`Diagram` by default.

    Example
    -------

    We build a functor into python functions.

    >>> x = Ty("x")
    >>> add = Box("add", x @ x, x)
    >>> from discopy import python
    >>> F = Functor({x: int}, {add: lambda a, b: a + b},
    ...             cod=python.Function)
    >>> copy = Copy(x)
    >>> bialgebra_l = copy @ copy >> Id(x) @ Swap(x, x) @ Id(x) >> add @ add
    >>> bialgebra_r = add >> copy
    >>> assert F(bialgebra_l)(54, 46) == F(bialgebra_r)(54, 46)

    >>> Equation(bialgebra_l, bialgebra_r, symbol="=").draw(
    ...     doctest="docs/_static/markov/bialgebra.svg")

    .. image:: /_static/markov/bialgebra.svg
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Copy) and hasattr(self.cod, "copy"):
            return self.cod.copy(self(other.dom), len(other.cod))
        if isinstance(other, Cofunction) and hasattr(
                self.cod.ar, "cofunction_factory")\
                and not isinstance(other, symmetric.Permutation):
            sizes = [finset.Nat(len(self(x))) for x in other.dom]
            return self.cod.ar.from_cofunction(finset.Cofunction.cofunction(
                other.cofunc.inside, sizes).inside, self(other.dom))
        if isinstance(other, Cofunction) and hasattr(self.cod, "copy")\
                and not isinstance(other, symmetric.Permutation):
            cofunction = getattr(self.cod, "cofunction", None)\
                or MarkovCategory.cofunction.__func__.__get__(self.cod)
            return cofunction(  # ty: ignore[invalid-argument-type]
                list(other.cofunc.inside), list(map(self, other.dom)))
        result = super().__call__(other)
        if isinstance(other, Box) and other.args\
                and isinstance(result, Box) and result.args:
            return other.flagged(result)
        return result


Box.__init__.__signature__ = Signature([
    *list(signature(monoidal.Box.__init__).parameters.values())[:-1], *(
        param.replace(kind=Parameter.KEYWORD_ONLY) for init in (
            cat.Box.__init__, Box.__init__)
        for param in signature(init).parameters.values()
        if param.default is not Parameter.empty)])

CMap = cmap.CMap[Diagram]

Diagram.box_factory = Box
Diagram.functor_factory = Functor
Hypergraph = hypergraph.Hypergraph[Diagram]
Diagram.copy_factory = Copy
Diagram.cofunction_factory = Cofunction
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.discard_factory = Discard
Diagram.sum_factory = Sum
Id = Diagram.id


class Equation(symmetric.Equation):
    """ The :class:`symmetric.Equation` of Markov diagrams. """
    up_to = staticmethod(Diagram.to_hypergraph)


__getattr__ = deprecated_alias(__name__, {"Merge": "discopy.comarkov.Merge"})


class TermBase(symmetric.TermBase):
    """
    A term of a category with copies and discards, i.e. of the kappa
    calculus with contraction and weakening: a
    :class:`~discopy.symmetric.TermBase` where a variable occurs any number
    of times. The context of a term is its distinct free variables in the
    order of their first occurrence: an :class:`Application` copies the
    ones its function and its argument share, a :class:`Kappa` discards
    the ones its body does not use.

    Nothing is assumed of a box: a discard need not be natural, so that a
    statement whose variable is not used stays, as does one whose variable
    is used twice, a copy of the output of a box being no two boxes. Beta
    reduction only inlines a variable used exactly once, and a term
    evaluates to a diagram up to the axioms of copy-discard categories,
    see :class:`Equation`.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> f, g = Box("f", x, y), Box("g", y @ y, x)
    >>> diagram = Diagram.copy(x) >> f @ f >> g
    >>> print(diagram.to_term())
    x(lambda x0: g(f(x0), f(x0)))
    >>> assert Equation(diagram.to_term().eval(), diagram)

    >>> shared = f >> Diagram.copy(y) >> g
    >>> print(shared.to_term().normal_form())
    x(lambda x0: let(f(x0), lambda x1: g(x1, x1)))
    >>> unused = f @ x >> Diagram.discard(y) @ x
    >>> print(unused.to_term().normal_form())
    (x @ x)(lambda x0, x1: let(f(x0), lambda x2: x1, offset=0))
    >>> assert Equation(unused.to_term().eval(), unused)
    >>> assert not Equation(unused, Diagram.discard(x) @ x)
    """
    strategy = classmethod(symmetric.TermBase.strategy.__func__)

    @classmethod
    def rewire(cls, box, arguments):
        """ A cofunction is read as its inputs, copied and discarded. """
        return [arguments[i] for i in box.cofunc.inside]\
            if isinstance(box, Cofunction) else super().rewire(box, arguments)

    @staticmethod
    def wire(functor, wiring, dom):
        """
        The image under a functor of the wiring from a type to its wires
        at the given indices: that of their cofunction in its domain, which
        copies and discards them.
        """
        return functor(functor.dom.from_cofunction(wiring, dom))

    @axiom
    def eta(cls, term: Self) -> AbstractEquation:
        """
        Eta expansion: a term and its expansion evaluate to diagrams equal
        up to the axioms of copy-discard categories.
        """
        return Equation(term.expand().eval(), term.eval())


class Variable(TermBase, symmetric.Variable):
    """
    A variable with a name and a type of one wire, an identity diagram.

    Parameters:
        name : The name of the variable.
        cod : The type of the variable.
    """


class Constant(TermBase, symmetric.Constant):
    """
    A box as a term, with its domain as stack.

    Parameters:
        box : The box.
    """


class Application(TermBase, symmetric.Application):
    """
    The application of a term to an argument with no stack: the variables
    they share are copied, and their context is that of the function with
    the variables of the argument where its stack was, each one where it
    first occurs.

    Parameters:
        func : The term that is applied.
        arg : The argument, a term with no stack.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> g, a = Constant(Box("g", x @ x, y)), Variable("a", x)
    >>> assert g(a, a).freevars == [a] and g(a, a).dom == x
    >>> assert g(a, a).eval() == Copy(x) >> g.box
    """
    @staticmethod
    def share(*contexts):
        """ The distinct free variables of terms side by side. """
        return list(dict.fromkeys(x for context in contexts for x in context))

    def eval(self, functor=None):
        functor = self.identity(functor)
        left, _, right = self.func.context
        stack = list(range(len(self.stack)))
        before, _, after = self.context
        source = before + stack + after
        wiring = [source.index(wire)
                  for wire in left + self.arg.freevars + stack + right]
        return self.wire(functor, wiring, self.dom) >> super().eval(functor)


class Kappa(TermBase, symmetric.Kappa):
    """
    The abstraction of some ``variables`` in a ``body``, in any order and
    whether it uses them or not: the ones it does not use are discarded.

    Parameters:
        variables : The variables to bind, in the order of the stack.
        body : The term in which they are bound.
        offset : The number of free variables left of the stack, needed
            when nothing says where it is: no stack in the body, which
            uses none of the variables.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> f, a, b = Constant(Box("f", x, y)), Variable("a", x), Variable("b", y)
    >>> term = Kappa((b, a), f(a))
    >>> assert term == (y @ x)(lambda b, a: f(a))
    >>> assert term.eval() == Discard(y) @ f.box
    >>> print(Kappa((b, ), f(a), 1))
    y(lambda b: f(a), offset=1)
    >>> assert Kappa((b, ), f(a), 1).eval() == x @ Discard(y) >> f.box
    >>> Kappa((a, a), f(a))
    Traceback (most recent call last):
        ...
    ValueError: Expected distinct variables to bind in f(a), got a, a.
    """
    unbound = messages.NOT_DISTINCT

    @staticmethod
    def binds(variables, body):
        """ Whether the variables are distinct: a body need not use them. """
        # pylint: disable=unused-argument  # a discarded variable is not used
        return len(set(variables)) == len(variables)


class Let(Application, symmetric.Let):
    """
    The statement ``let x = c in e`` of a category with copies and
    discards, see :class:`~discopy.monoidal.Let`, inlined only when it uses
    its variable exactly once: a copy of the output of a box is no two
    boxes, and a discard of it no box at all.

    Parameters:
        func : The kappa of the variables over the body.
        arg : The expression.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> f, g = Constant(Box("f", x, y)), Constant(Box("g", y @ y, x))
    >>> term = let(f(Variable("a", x)), lambda b: g(b, b))
    >>> assert term.normal_form() == term
    """
    @staticmethod
    def contractible(func, arg):
        """
        Whether a statement is a redex to contract: one of a symmetric
        category that uses its variable exactly once, neither copying nor
        discarding its expression.
        """
        return symmetric.Let.contractible(func, arg)\
            and func.body.count(func.head) == 1


type Term = Variable | Constant | Application | Kappa | Let


@dataclass
class Sampler(symmetric.Sampler):
    """
    Samples a term of a category with copies and discards as a
    :class:`~discopy.symmetric.Sampler` does, each subterm using its
    variables in an order of its own, one of them twice or not at all.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> v, w = Variable("v", x), Variable("w", x)
    >>> print(Sampler(TermBase, iter([0, 0, 1]), [x], "a").state(y, (v, w)))
    c0(v, w, v)
    >>> print(Sampler(TermBase, iter([0, 1, 2]), [x], "a").state(y, (v, w)))
    c0(v)
    """
    def shuffle(self, bound):
        """ A rotation of the variables with the first copied or dropped. """
        bound = super().shuffle(bound)
        kind = self.choose(range(4)) if bound else 0
        return bound + bound[:1] if kind == 1\
            else bound[1:] if kind == 2 else bound


TermBase.functor, TermBase.sampler_factory = Functor.id(Diagram), Sampler
TermBase.variable_factory, TermBase.constant_factory = Variable, Constant
TermBase.application_factory, TermBase.kappa_factory = Application, Kappa
TermBase.let_factory = Let
Diagram.term_factory = Ty.term_factory = TermBase


Bubble = Box.from_args
