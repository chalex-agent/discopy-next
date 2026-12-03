# -*- coding: utf-8 -*-

"""
The opposite of a category, i.e. the same objects with every arrow the other
way round: an arrow ``f : x -> y`` of the opposite is an arrow
``f.inside : y -> x`` of the underlying ``category``.

Composition is reversed and the tensor is not, so the opposite of a monoidal
or symmetric category is monoidal or symmetric, with the swap the other way
round. The opposite of a Markov category is comarkov, its copies read
backwards as merges, and vice versa: :class:`Markov` and :class:`Comarkov`
swap the two.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Category
    Monoidal
    Symmetric
    Markov
    Comarkov

Example
-------
A :class:`~discopy.python.finset.Function` sends each input to an output,
so that the merge of two elements is an arrow from ``2`` to ``1``. Its
opposite is the category of cofunctions, i.e. functions read backwards, where
the copy is an arrow from ``1`` to ``2``:

>>> from discopy.abc import Nat
>>> from discopy.python.finset import Function
>>> FinSetOp = Markov[Function]
>>> copy = FinSetOp.copy(Nat(1))
>>> assert copy == FinSetOp(Function.merge(Nat(1)))
>>> assert (copy.dom, copy.cod) == (Nat(1), Nat(2))

Composition is that of the underlying category in the other order:

>>> discard = FinSetOp.discard(Nat(1))
>>> assert copy >> discard @ Nat(1) == FinSetOp.id(Nat(1))
>>> assert (copy >> discard @ Nat(1)).inside\\
...     == (discard @ Nat(1)).inside >> copy.inside
"""

from __future__ import annotations

import sys
from dataclasses import dataclass

from discopy import abc, cat, monoidal, symmetric
from discopy.abc import (
    ComarkovCategory, MarkovCategory, MonoidalCategory, SymmetricCategory)
from discopy.testable import Serialisable, TestableGeneric
from discopy.python import finset
from discopy.utils import (
    assert_isinstance, classproperty, factory_name, get_origin, unbiased)

NO_TREE = "The opposite of a category has no tree: it reads back from the "\
    "class of its arrow, which a tree does not name."


@dataclass
class Category[category](
        abc.Category, TestableGeneric, Serialisable["Category"]):
    """
    An arrow of the opposite of ``category``, i.e. an arrow ``inside`` of the
    category read from its codomain to its domain.

    Parameters:
        inside (category) : The arrow of the category, the other way round.

    .. admonition:: Summary

        .. autosummary::

            id
            then
    """
    category = cat.Arrow
    ob = classproperty(lambda cls: cls.category.ob)

    @classmethod
    def checked_params(cls) -> tuple:
        """ The default category, for the class itself, and integer matrices,
        a category with every structure an opposite reads, copies and merges
        included. """
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.matrix import Matrix
        return (cls.category, Matrix[int])

    inside: category

    def __post_init__(self):
        assert_isinstance(self.inside, self.category)

    @property
    def dom(self):
        """ The domain of the opposite arrow, the codomain of ``inside``. """
        return self.inside.cod

    @property
    def cod(self):
        """ The codomain of the opposite arrow, the domain of ``inside``. """
        return self.inside.dom

    def __repr__(self):
        factory, category = map(
            factory_name, (get_origin(type(self)), self.category))
        return f"{factory}[{category}]({self.inside!r})"

    @classmethod
    def id(cls, dom=None) -> Category:
        """
        The identity, i.e. the identity of the category.

        Parameters:
            dom : The object on which to take the identity.
        """
        return cls(cls.category.id(cls.ob() if dom is None else dom))

    @unbiased
    def then(self, other: Category) -> Category:
        """
        Composition, i.e. the composition of the category in the other order.

        Parameters:
            other : The arrow to compose with.
        """
        assert_isinstance(other, type(self))
        return type(self)(other.inside >> self.inside)

    @classmethod
    def strategy(cls, *, dom=None, cod=None, **params):
        """
        Generate the arrows of the category the other way round, i.e. those
        of its strategy from ``cod`` to ``dom``.
        """
        return cls.category.strategy(dom=cod, cod=dom, **params).map(cls)

    @classmethod
    def environment(cls) -> dict:
        """
        The namespace of :class:`Testable`, with that of the category on top
        so that the representation of ``inside`` reads back too: its own
        environment, or the public names of its module when it has none.
        """
        module = vars(sys.modules[cls.category.__module__])
        public = {
            name: value for name, value in module.items()
            if not name.startswith("_")}
        return dict(super().environment(), **getattr(
            cls.category, "environment", lambda: public)())

    serialisation = Serialisable.serialisation.inapplicable(NO_TREE)


class Monoidal(Category, MonoidalCategory):
    """
    An arrow of the opposite of a monoidal ``category``, with the tensor of
    the category, i.e. the opposite of a monoidal category is monoidal.

    Parameters:
        inside (category) : The arrow of the category, the other way round.
    """
    category = monoidal.Diagram

    @classmethod
    def checked_params(cls) -> tuple:
        """ Integer matrices only: free diagrams are compared on the nose,
        where their opposite does not interchange. """
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.matrix import Matrix
        return (Matrix[int], )

    @unbiased
    def tensor(self, other: Monoidal) -> Monoidal:
        """
        The tensor, i.e. the tensor of the category in the same order.

        Parameters:
            other : The arrow to tensor with.
        """
        assert_isinstance(other, type(self))
        inside = self.inside @ other.inside  # ty: ignore[unsupported-operator]
        return type(self)(inside)


class Symmetric(Monoidal, SymmetricCategory):
    """
    An arrow of the opposite of a symmetric ``category``, with the swap of
    the category the other way round.

    Parameters:
        inside (category) : The arrow of the category, the other way round.
    """
    category = symmetric.Diagram

    @classmethod
    def swap(cls, left, right) -> Symmetric:
        """
        The swap of ``left`` and ``right``, i.e. that of ``right`` and
        ``left`` in the category.

        Parameters:
            left : The object on the left of the swap.
            right : The object on the right of the swap.
        """
        return cls(cls.category.swap(right, left))


class Markov(Symmetric, MarkovCategory):
    """
    An arrow of the opposite of a comarkov ``category``, whose copies are the
    merges of the category: the opposite of :class:`finset.Function
    <discopy.python.finset.Function>` by default, i.e.
    :class:`finset.Cofunction <discopy.python.finset.Cofunction>`, the free
    Markov category on one object.

    Parameters:
        inside (category) : The arrow of the category, the other way round.
    """
    category = finset.Function

    @classmethod
    def copy(cls, x, n: int = 2) -> Markov:
        """
        The ``n`` copies of ``x``, i.e. their merge in the category.

        Parameters:
            x : The object to copy.
            n : The number of copies.
        """
        return cls(
            cls.category.merge(x, n))  # ty: ignore[invalid-argument-type]


class Comarkov(Symmetric, ComarkovCategory):
    """
    An arrow of the opposite of a Markov ``category``, whose merges are the
    copies of the category: the opposite of :class:`Markov` by default, i.e.
    :class:`finset.Function <discopy.python.finset.Function>` again.

    Parameters:
        inside (category) : The arrow of the category, the other way round.
    """
    category = Markov[finset.Function]

    @classmethod
    def merge(cls, x, n: int = 2) -> Comarkov:
        """
        The merge of ``n`` copies of ``x``, i.e. its copy in the category.

        Parameters:
            x : The object to merge.
            n : The number of copies.
        """
        return cls(cls.category.copy(x, n))
