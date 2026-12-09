# -*- coding: utf-8 -*-

"""
The free compact category on a symmetric traced category, or more generally the
free ribbon category on a balanced traced category.

Concretely, this is a "glorification of the construction of the integers from
the natural numbers". This so-called Int-construction first appeared in Joyal,
Street & Verity :cite:p:`JoyalEtAl96`. It is sometimes called the "geometry of
interaction" construction, see :cite:t:`Abramsky96`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Pair
    Ribbon
    Compact
    Semicompact
    Functor
    Net
    Box
    Agent
    Interaction
    Token
    Execution
    Rewriter
    Name
    Term
    Configuration

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        Int
        combinators
        invariance

Example
-------

>>> from discopy.lambek import pregroup
>>> from discopy.lambek.pregroup import Word, Cup, Diagram, Functor
>>> s, n = map(pregroup.Ty, "sn")
>>> Alice, loves, Bob\\
...     = Word("Alice", n), Word("loves", n.r @ s @ n.l), Word("Bob", n)
>>> who = Word("who", n.r @ n @ (n.r @ s).l)
>>> noun_phrase = Alice @ who @ loves @ Bob\\
...     >> Cup(n, n.r) @ n @ Diagram.cups((n.r @ s).l, n.r @ s) @ Cup(n.l, n)

>>> from discopy.frobenius import Ty as T, Diagram as D, Box, Swap
>>> S, N = map(T, "SN")
>>> F = Functor(
...     ob_map={s: Ty[T](S), n: Ty[T](N)},
...     ar_map={Alice: Box("A", T(), N),
...         who: Box("W", S @ N, N @ N),
...         loves: Box("L", N @ N, S),
...         Bob: Box("B", T(), N)},
...     cod=Int(D))
>>> image = F(noun_phrase).inside.to_hypergraph().interchange(1, 3)\\
...     .to_diagram().interchange(1, 2).naturality(2, left=False)

>>> from discopy.monoidal import Equation
>>> Equation(noun_phrase, image, symbol="$\\\\mapsto$").draw(
...     doctest="docs/_static/int/alice-loves-interaction.svg")

.. image:: /_static/int/alice-loves-interaction.svg
    :align: center
"""

from __future__ import annotations
from types import FunctionType
from typing import Callable, Self, Sequence, cast, overload
from dataclasses import dataclass
from functools import wraps
from itertools import combinations
from operator import index

from discopy import (
    balanced,
    cat,
    compact,
    monoidal,
    frobenius,
    hypergraph,
    pivotal,
    rewrite,
    ribbon,
    symmetric,
    messages
)
from discopy.abc import (
    BalancedCategory, CompactCategory, DaggerCategory,
    DaggerMonoidalCategory, MonoidalCategory, Nat, Pregroup, RibbonCategory,
    RigidCategory, SymmetricCategory, TracedCategory)
from discopy.kleisli.additive import Channel, Tagged
from discopy.kleisli.monad import Maybe
from discopy.testable import (
    Axiom, Equation, Equation as AbstractEquation, Testable, TestableGeneric,
    axiom, quotient)
from discopy.cat import assert_iscomposable
from discopy.feedback import symmetric as traced
from discopy.python import finset
from discopy.utils import (
    AxiomError, BinaryBoxConstructor, category, classproperty, unbiased,
    assert_isinstance,
    factory_name, from_tree, get_origin, resolve_factory)


@dataclass(unsafe_hash=True)
class Ty[natural](Pregroup, TestableGeneric):
    """
    An integer type is a pair of :attr:`natural` types.

    Parameters:
        positive : The positive half of the type.
        negative : The negative half of the type.

    Note
    ----
    Integer types are parameterised by natural types, e.g.

    >>> from discopy.abc import Nat
    >>> assert Ty == Ty[ribbon.Ty] and Ty[Nat].natural == Nat

    The prefix operator ``-`` reverses positive and negative, e.g.

    >>> x, y, z = (Ty[Nat](Nat(n)) for n in (1, 2, 3))
    >>> assert x @ -y @ z == Ty[Nat](Nat(1) @ Nat(3), Nat(2))

    The negative halves of a tensor come in reverse order, as the duals of
    a rigid category do; :attr:`negatives` is the hook that orders them,
    which :class:`lens.Ty <discopy.lens.Ty>` overrides to keep them
    side by side.

    >>> from discopy.ribbon import Ty as T
    >>> x, y = Ty(T("x"), T("x'")), Ty(T("y"), T("y'"))
    >>> assert x @ y == Ty(T("x") @ T("y"), T("y'") @ T("x'"))
    """
    ob = type(None)

    @classmethod
    def checked_params(cls) -> tuple:
        """ The default :attr:`natural` types, for the class itself. """
        return (cls.natural, )

    natural = ribbon.Ty
    negatives = staticmethod(reversed)

    unitality = Pregroup.unitality.inapplicable(messages.PAIR_TYPES)
    associativity = Pregroup.associativity.inapplicable(messages.PAIR_TYPES)
    then_is_tensor = Pregroup.then_is_tensor.inapplicable(messages.PAIR_TYPES)
    ax = Pregroup.ax.inapplicable(messages.PAIR_TYPES)
    cut = Pregroup.cut.inapplicable(messages.PAIR_TYPES)

    @classmethod
    def strategy(cls):
        """
        Generate pairs of :attr:`natural` types of at most two generators
        each: two tell the conventions of cups and caps apart, while the
        terms of the laws on integer diagrams grow with the square of the
        width of their types.

        >>> from hypothesis import find
        >>> from discopy.compact import Ty as T
        >>> pair = find(Ty[T].strategy(), lambda x: len(x.positive) > 1)
        >>> assert len(pair.positive) == 2
        """
        from hypothesis import strategies as st

        types = st.lists(cls.natural.generator_strategy(), max_size=2).map(
            lambda xs: cls.natural().tensor(*xs))
        return st.tuples(types, types).map(lambda pair: cls(*pair))

    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None):
        """ Generate pairs of atomic :attr:`natural` types. """
        # pylint: disable=unused-argument  # a pair has one colour
        from hypothesis import strategies as st

        atoms = cls.natural.generator_strategy()
        return st.tuples(atoms, atoms).map(lambda pair: cls(*pair))

    positive: natural
    negative: natural

    def __init__(self, positive=None, negative=None):
        positive, negative = (
            self.natural() if x is None else x for x in (positive, negative))
        positive, negative = (
            x if isinstance(x, type(self).natural)
            else type(self).natural.cast(x)
            for x in (positive, negative))
        self.positive, self.negative = positive, negative

    def __iter__(self):
        yield self.positive
        yield self.negative

    def __bool__(self):
        return bool(self.positive) or bool(self.negative)

    def to_tree(self) -> dict:
        """
        Serialise an integer type, with the name of its natural types, each
        half as its tree or, when it has none, e.g. an integer, as itself.

        >>> from discopy.utils import dumps, loads
        >>> from discopy.ribbon import Ty as T
        >>> for x in (Ty[T](T("x"), T("y")), Ty[int](1, 2)):
        ...     assert loads(dumps(x)) == x
        """
        positive, negative = (
            half.to_tree() if hasattr(half, "to_tree") else half
            for half in (self.positive, self.negative))
        return {
            "factory": factory_name(get_origin(type(self))),
            "natural": factory_name(self.natural),
            "positive": positive, "negative": negative}

    @classmethod
    def from_tree(cls, tree: dict) -> Ty:
        """ Decode a serialised integer type, see :meth:`to_tree`. """
        factory = cls[resolve_factory(tree["natural"])]
        return factory(*(
            from_tree(half) if isinstance(half, dict) else half
            for half in (tree["positive"], tree["negative"])))

    def __repr__(self):
        factory, natural = map(
            factory_name, (get_origin(type(self)), self.natural))
        return f"{factory}[{natural}]"\
            f"(positive={self.positive!r}, negative={self.negative!r})"

    def __str__(self):
        try:
            negatives = self.negatives(self.negative)
            return " @ ".join(list(map(str, self.positive)) + [
                f"-{x}" for x in negatives])  # ty: ignore[not-iterable]
        except TypeError:  # e.g. when Ty.natural == int
            return repr(self)

    @classmethod
    def unit(cls) -> Ty:
        return cls()

    def __pow__(self, n_times: int) -> Self:
        """
        The tensor of a pair with itself ``n_times``.

        >>> from discopy.ribbon import Ty as T
        >>> x = Ty[T](T("x"), T("y"))
        >>> assert x ** 2 == x @ x and x ** 0 == Ty[T]()
        """
        return type(self)().tensor(*index(n_times) * [self])

    def tensor(self, *others: Ty):
        if any(not isinstance(other, type(self)) for other in others):
            return NotImplemented
        unit = type(self).natural()
        positive = unit.tensor(*(x.positive for x in (self, ) + others))
        negative = unit.tensor(
            *(x.negative for x in self.negatives((self, ) + others)))
        return type(self)(positive, negative)

    __matmul__ = tensor

    def __rmatmul__(self, other):
        """ A type does not whisker: the tensor with anything but a type of
        the same natural numbers is undefined. """
        return NotImplemented

    def __neg__(self):
        positive, negative = self
        return type(self)(negative, positive)

    l = r = property(__neg__)

    @property
    def is_atomic(self) -> bool:
        """
        Whether a pair of types is a generator, i.e. of atomic halves, an
        integer half being atomic when it is one, as a :class:`Nat` is.

        >>> assert Ty[int](1, 1).is_atomic and not Ty[int](1, 2).is_atomic
        """
        return all((Nat(half) if isinstance(half, int) else half).is_atomic
                   for half in self)

    def split(self, n: int | tuple[int, int] = 1, left: bool = False
              ) -> tuple[Ty, Ty]:
        """
        The pair of types that tensor to ``self``, the second with ``n`` atoms
        on each half, or the first when ``left``.

        Parameters:
            n : The number of atoms of each half to split off, or one number
                per half.
            left : Whether to split them off the left rather than the right.

        Note
        ----
        An integer type is not a sequence of atoms: positive and negative
        atoms commute, i.e. ``x @ -y == -y @ x``, so there is no slicing.
        The negative halves of the two factors are tensored in the order of
        :attr:`negatives`, which is where the negative half is cut.

        >>> from discopy.ribbon import Ty as T
        >>> x, y = Ty(T("x"), T("x'")), Ty(T("y"), T("y'"))
        >>> assert (x @ y).split() == (x, y) == (x @ y).split(left=True)
        >>> assert (x @ y).split((1, 0))\\
        ...     == (Ty(T("x"), T("y'") @ T("x'")), Ty(T("y")))
        """
        positive, negative = self
        n_pos, n_neg = (n, n) if isinstance(n, int) else n
        if not 0 <= n_pos <= len(positive) or not 0 <= n_neg <= len(negative):
            raise ValueError(messages.NOT_SPLITTABLE.format(n, self))
        i, j = (n_pos, n_neg) if left else (
            len(positive) - n_pos, len(negative) - n_neg)
        cut, _ = self.negatives((j, len(negative) - j))
        first_negative, second_negative = self.negatives(
            (negative[:cut], negative[cut:]))
        return (type(self)(positive[:i], first_negative),
                type(self)(positive[i:], second_negative))


class Pair(Ty):
    """
    A pair of :attr:`natural` types tensored side by side, the negative
    halves in the order of the positive ones: the objects of
    :class:`Semicompact`, over a symmetric category.

    Parameters:
        positive : The half of the type that goes forward.
        negative : The half of the type that goes backward.

    Example
    -------
    >>> from discopy.feedback.symmetric import Ty as T
    >>> x, y = Pair[T](T("x"), T("x'")), Pair[T](T("y"), T("y'"))
    >>> assert x @ y == Pair[T](T("x", "y"), T("x'", "y'"))
    """
    natural = traced.Ty
    negatives = staticmethod(tuple)


@dataclass(unsafe_hash=True)
class Ribbon[natural](
        RibbonCategory, DaggerMonoidalCategory, TestableGeneric):
    """
    An integer diagram from ``x`` to ``y`` is a :attr:`natural` diagram
    from ``x.positive @ y.negative`` to ``y.positive @ x.negative``, i.e.
    the positive halves go forward and the negative halves backward. Over a
    balanced traced :attr:`natural` category, they form its free ribbon
    category :cite:p:`JoyalEtAl96`, the inverses of its braid and twist being
    their daggers.

    Parameters:
        inside : The natural diagram inside.
        dom : The domain of the diagram, i.e. its input.
        cod : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> from discopy.ribbon import Ty as T, Box
    >>> x, y = Ty[T]("x", "u"), Ty[T]("y", "v")
    >>> f = Ribbon(Box("f", T("x", "v"), T("y", "u")), x, y)
    >>> assert f.inside.dom == x.positive @ y.negative
    >>> assert f.inside.cod == y.positive @ x.negative

    Note
    ----
    By default we take ``natural = ribbon.Diagram``, the free balanced traced
    category. Over a symmetric traced one, take :class:`Compact` instead, or
    let :func:`Int` choose.
    """
    @classmethod
    def checked_params(cls) -> tuple:
        """
        None: the planar categories have no normal form to compare the
        insides of their integer diagrams by yet.
        """
        return ()

    ar = classproperty(lambda cls: cls)
    natural = ribbon.Diagram

    ob = classproperty(lambda cls: Ty[cls.natural.ob])

    inside: natural
    dom: Ty
    cod: Ty

    @classmethod
    def Equation(cls, *terms: Ribbon) -> AbstractEquation:
        """
        The equation of a law, compared by the boundaries of its terms and
        by the equation of the :attr:`natural` category on their insides.

        Example
        -------
        >>> from discopy.compact import Ty as T, Box as B, Diagram as D
        >>> x = Ty[T](T("x"), T())
        >>> f = Ribbon[D](B("f", T("x"), T("x")), x, x)
        >>> assert Ribbon[D].Equation(f, f >> Ribbon[D].id(x))
        >>> assert not Ribbon[D].Equation(f, f >> f)
        """
        return Equation(*terms, up_to=lambda diagram: (
            diagram.dom, diagram.cod, quotient(cls.natural, diagram.inside)))

    @classmethod
    def strategy(cls, *, dom=None, cod=None, **params):
        """
        Generate integer diagrams, their insides drawn by the strategy of
        the :attr:`natural` category with the boundary they need, when it
        is symmetric, the planar categories having no normal form to
        compare their insides by yet.
        """
        from hypothesis import strategies as st
        if not issubclass(cls.natural, SymmetricCategory):
            raise NotImplementedError

        @st.composite
        def diagrams(draw):
            source = draw(cls.ob.strategy()) if dom is None else dom
            target = draw(cls.ob.strategy()) if cod is None else cod
            inside = draw(cls.natural.strategy(
                dom=source.positive @ target.negative,
                cod=target.positive @ source.negative, **params))
            return cls(inside, source, target)
        return diagrams()

    def __init__(self, inside: natural, dom: Ty, cod: Ty):
        assert_isinstance(inside, self.natural)
        if inside.dom != dom.positive @ cod.negative:
            raise ValueError(messages.WRONG_DOM.format(
                dom.positive @ cod.negative, inside.dom))
        if inside.cod != cod.positive @ dom.negative:
            raise ValueError(messages.WRONG_COD.format(
                cod.positive @ dom.negative, inside.cod))
        self.inside, self.dom, self.cod = inside, dom, cod

    def to_tree(self) -> dict:
        """
        Serialise an integer diagram, with the name of its natural category.

        >>> from discopy.utils import dumps, loads
        >>> from discopy.ribbon import Ty as T, Box
        >>> x, y = Ty[T]("x", "u"), Ty[T]("y", "v")
        >>> f = Ribbon(Box("f", T("x", "v"), T("y", "u")), x, y)
        >>> assert loads(dumps(f)) == f
        """
        return {
            "factory": factory_name(get_origin(type(self))),
            "natural": factory_name(self.natural),
            "inside": self.inside.to_tree(),
            "dom": self.dom.to_tree(),
            "cod": self.cod.to_tree()}

    @classmethod
    def from_tree(cls, tree: dict) -> Ribbon:
        """ Decode a serialised integer diagram, see :meth:`to_tree`. """
        factory = cls[resolve_factory(tree["natural"])]
        return factory(*map(from_tree, (
            tree["inside"], tree["dom"], tree["cod"])))

    @classmethod
    def has_dagger(cls) -> bool:
        """
        Whether the integer diagrams have a dagger: when the :attr:`natural`
        category is a :class:`~discopy.abc.DaggerCategory`, so that a functor
        into integer diagrams over e.g. :class:`~discopy.python.Function`
        reads a daggered box off its :code:`ar_map`.

        >>> from discopy import compact, python
        >>> assert Compact[compact.Diagram].has_dagger()
        >>> assert not Compact[python.Function].has_dagger()
        """
        return issubclass(cls.natural, DaggerCategory)

    @classmethod
    def natural_braid(
            cls, left: natural.ob, right: natural.ob, inverse: bool = False
            ) -> natural:
        """
        The braid of the :attr:`natural` category or its inverse, i.e. the
        dagger of the braid.

        Parameters:
            left : The natural type on the left of the braid.
            right : The natural type on the right of the braid.
            inverse : Whether to take the inverse, from ``right @ left``.
        """
        braid = cls.natural.braid(left, right)
        return braid.dagger() if inverse\
            else braid  # ty: ignore[invalid-return-type]

    @classmethod
    def natural_twist(cls, dom: natural.ob, inverse: bool = False) -> natural:
        """
        The twist of the :attr:`natural` category or its inverse, i.e. the
        dagger of the twist.

        Parameters:
            dom : The natural type to twist.
            inverse : Whether to take the inverse twist.
        """
        twist = cls.natural.twist(dom)
        if inverse:
            twist = twist.dagger()
        return twist  # ty: ignore[invalid-return-type]

    @unbiased
    def then(self, other: Ribbon):
        """
        The composition of two integer diagrams.

        Parameters:
            other : The other diagram with which to compose.

        Example
        -------

        >>> from discopy.ribbon import Ty as T, Diagram as D, Box as B
        >>> x0, y0, z0 = map(T, [obj + "0" for obj in "xyz"])
        >>> x1, y1, z1 = map(T, [obj + "1" for obj in "xyz"])
        >>> X, Y, Z = Ty[T](x0, x1), Ty[T](y0, y1), Ty[T](z0, z1)
        >>> f = Int(D)(B("f", x0 @ y1, y0 @ x1), X, Y)
        >>> g = Int(D)(B("g", y0 @ z1, z0 @ y1), Y, Z)
        >>> (f >> g).draw(doctest="docs/_static/int/composition.svg")

        .. image:: /_static/int/composition.svg
            :align: center

        Note
        ----

        In the compact case, composition is equivalent to symmetric feedback:

        >>> from discopy.interaction import *
        >>> from discopy.compact import Ty, Box, Swap, Cup, Cap
        >>> x0, y0, z0 = map(Ty, ["x0", "y0", "z0"])
        >>> x1, y1, z1 = map(Ty, ["x1", "y1", "z1"])
        >>> f_, g_ = Box("f", x0 @ y1, x1 @ y0), Box("g", y0 @ z1, y1 @ z0)
        >>> caps = (x0 @ Cap(y1, y1.r) @ Cap(y0.r, y0) @ z1).foliation()
        >>> cups = (x1 @ Cup(y0, y0.r) @ Cup(y1.r, y1) @ z0).foliation()
        >>> symmetric_feedback =\\
        ...     caps >> (f_ @ Swap(y1.r, y0.r) @ g_).foliation() >> cups
        >>> symmetric_feedback.draw(
        ...     doctest="docs/_static/int/symmetric-feedback.svg")

        .. image:: /_static/int/symmetric-feedback.svg
            :align: center
        """
        assert_iscomposable(self, other)
        x, u = self.dom
        y, v = self.cod
        z, w = other.cod
        braid = self.natural_braid
        dom, cod = type(self.dom)(x, u), type(self.cod)(z, w)
        inside = (
            x @ braid(w, v)
            >> self.inside @ w
            >> y @ braid(w, u, inverse=True)
            >> other.inside @ u
            >> z @ braid(v, u)).trace(n=v if isinstance(v, int) else len(v))
        return type(self)(inside, dom, cod)

    @classmethod
    def id(cls, dom: Ty | None = None) -> Ribbon:
        """
        The identity on an integer type.

        Parameters:
            dom : The integer type on which to take the identity.

        Example
        -------

        >>> from discopy.ribbon import Ty as T, Diagram as D, Box as B
        >>> x, y, u, v = map(Ty[T], "xyuv")
        >>> f = Int(D)(B("f", T("x", "v"), T("y", "u")), x @ -u, y @ -v)
        >>> (Int(D).id(x @ -u) >> f).draw(
        ...     doctest="docs/_static/int/idl.svg")

        .. image:: /_static/int/idl.svg
            :align: center

        >>> (f >> Int(D).id(y @ -v)).draw(
        ...     doctest="docs/_static/int/idr.svg")

        .. image:: /_static/int/idr.svg
            :align: center
        """
        dom = cls.ob() if dom is None else dom
        positive, negative = dom
        inside = cls.natural.id(positive) @ cls.natural_twist(negative)
        return cls(inside, dom, dom)

    @unbiased
    def tensor(self, other):
        """
        The tensor of two integer diagrams.

        Parameters:
            other : The other diagram to tensor.

        Example
        -------

        >>> from discopy.ribbon import Ty as T, Diagram as D, Box as B
        >>> x, y, u, v = map(Ty[T], "xyuv")
        >>> x_, y_, u_, v_ = map(lambda x: Ty[T](x + "_"), "xyuv")
        >>> f = Int(D)(B("f", T("x", "v"), T("y", "u")), x @ -u, y @ -v)
        >>> f_ = Int(D)(
        ...     B("f_", T("x_", "v_"), T("y_", "u_")), x_ @ -u_, y_ @ -v_)
        >>> (f @ f_).draw(doctest="docs/_static/int/tensor.svg")

        .. image:: /_static/int/tensor.svg
            :align: center
        """
        x, u, y, v = tuple(self.dom) + tuple(self.cod)
        x_, _, _, v_ = tuple(other.dom) + tuple(other.cod)
        braid = self.natural_braid
        inside = braid(x, x_) @ braid(v, v_, inverse=True)\
            >> x_ @ self.inside @ v_\
            >> braid(y, x_, inverse=True) @ braid(v_, u, inverse=True)\
            >> y @ other.inside @ u
        return type(self)(inside, self.dom @ other.dom, self.cod @ other.cod)

    @classmethod
    def braid(cls, left: Ty, right: Ty) -> Ribbon:
        """
        The braid of integer diagrams is given by the following diagram:

        >>> from discopy.ribbon import Ty as T, Diagram as D, Box as B
        >>> x, u, y, v = map(Ty[T], "xuyv")
        >>> Ribbon.braid(x @ -u, y @ -v).draw(
        ...     doctest="docs/_static/int/braid.svg")

        .. image:: /_static/int/braid.svg
            :align: center

        Parameters:
            left : The left input of the braid.
            right : The right input of the braid.
        """
        braid, twist = cls.natural_braid, cls.natural_twist
        x, u = left
        y, v = right
        braids = braid(x, y) @ braid(v, u, inverse=True) >> y @ (
            braid(v, x, inverse=True) >> braid(x, v, inverse=True)) @ u
        twists = y @ x @ twist(v, inverse=True) @ twist(u, inverse=True)
        return cls(braids >> twists, left @ right, right @ left)

    @classmethod
    def cups(cls, left: Ty, right: Ty) -> Ribbon:
        """
        The integer cups are given by natural identities.

        Parameters:
            left : The left-hand side of the cups.
            right : The right-hand side of the cups.

        Example
        -------

        This is what the snake equations look like:

        >>> from discopy.monoidal import Equation
        >>> X = Ty("X")
        >>> Equation(
        ...     Ribbon.caps(X, -X) @ X >> X @ Ribbon.cups(-X, X),
        ...     Ribbon.id(X),
        ...     X @ Ribbon.caps(-X, X) >> Ribbon.cups(X, -X) @ X).draw(
        ...         doctest="docs/_static/int/int-snake-equations.svg")

        .. image:: /_static/int/int-snake-equations.svg
            :align: center
        """
        left.assert_isadjoint(right)
        inside = cls.natural.id(left.positive @ left.negative)
        return cls(inside, left @ right, type(left)())

    @classmethod
    def caps(cls, left: Ty, right: Ty) -> Ribbon:
        """
        The integer caps are given by natural identities.

        Parameters:
            left : The left-hand side of the caps.
            right : The right-hand side of the caps.
        """
        right.assert_isadjoint(left)
        inside = cls.natural.id(left.positive @ left.negative)
        return cls(inside, type(left)(), left @ right)

    def dagger(self):
        """
        The dagger of an integer diagram is given by the dagger of its inside.

        >>> from discopy.ribbon import Ty as T, Diagram as D, Box as B
        >>> x, y, u, v = map(Ty[T], "xyuv")
        >>> f = Int(D)(B("f", T("x", "v"), T("y", "u")), x @ -u, y @ -v)
        >>> from discopy.monoidal import Equation
        >>> Equation(f, f[::-1], symbol="$\\\\mapsto$").draw(
        ...     doctest="docs/_static/int/dagger.svg")

        .. image:: /_static/int/dagger.svg
            :align: center
        """
        return type(self)(self.inside.dagger(), self.cod, self.dom)

    def __getitem__(self, key):
        if key == slice(None, None, -1):
            return self.dagger()
        raise IndexError

    def draw(self, **params):
        """ The drawing of an integer diagram is the drawing of its inside. """
        return self.inside.draw(**params)

    def simplify(self):
        """
        Simplify by going back and forth to :class:`Hypergraph`.

        Example
        -------
        >>> from discopy import frobenius
        >>> x = Ty[frobenius.Ty]("x")
        >>> D = Int(frobenius.Diagram)
        >>> left_snake = D.id(-x).transpose(left=True)
        >>> right_snake = D.id(-x).transpose(left=False)
        >>> assert left_snake.simplify() == D.id(x) == right_snake.simplify()

        >>> from discopy.monoidal import Equation
        >>> Equation(left_snake, Equation(
        ...     D.id(x), right_snake, symbol="$\\\\leftarrow$"),
        ...         symbol="$\\\\rightarrow$").draw(
        ...             doctest="docs/_static/int/simplify.svg")

        .. image:: /_static/int/simplify.svg
            :align: center
        """
        return type(self)(self.inside.simplify(), self.dom, self.cod)

    @wraps(balanced.Diagram.naturality)
    def naturality(self, i: int, left=True, down=True, braid=None) -> Ribbon:
        return type(self)(
            self.inside.naturality(i, left, down, braid), self.dom, self.cod)

    def trace(self, n: int | tuple[int, int] = 1, left: bool = False
              ) -> Ribbon:
        """
        The trace of an integer diagram over the last ``n`` atoms of each half
        of its domain and codomain, or the first when ``left``, is the natural
        trace of its inside over the two halves at once, after the braids that
        bring them side by side on the right.

        Parameters:
            n : The number of atoms of each half to trace over, or one number
                per half.
            left : Whether to trace the atoms on the left or right.

        Example
        -------
        >>> from discopy.compact import Ty as T, Box, Diagram as D
        >>> a, a_, u, u_, b, b_ = map(T, ["a", "a'", "u", "u'", "b", "b'"])
        >>> A, U, B = Ty[T](a, a_), Ty[T](u, u_), Ty[T](b, b_)
        >>> f = Int(D)(
        ...     Box("f", a @ u @ u_ @ b_, b @ u @ u_ @ a_), A @ U, B @ U)
        >>> assert f.trace().dom == A and f.trace().cod == B
        >>> f.trace().draw(doctest="docs/_static/int/trace.svg")

        .. image:: /_static/int/trace.svg
            :align: center

        Note
        ----
        Integer diagrams are compact, so the trace is also the feedback loop
        made of cups and caps, up to the axioms of traced categories, which
        the hypergraph decides when the natural category is symmetric:

        >>> feedback = A @ Int(D).caps(U, -U) >> f @ -U\\
        ...     >> B @ Int(D).cups(U, -U)
        >>> assert f.trace().inside.to_hypergraph()\\
        ...     == feedback.inside.to_hypergraph()
        """
        (dom, traced), (cod, traced_cod) = (
            x.split(n, left)[::-1] if left else x.split(n, left)
            for x in (self.dom, self.cod))
        if traced != traced_cod:
            raise AxiomError(messages.NOT_TRACEABLE.format(traced, traced_cod))
        if not traced:
            return self
        (a, a_), (b, b_), (u, u_) = dom, cod, traced
        braid = self.natural_braid
        inside = braid(a @ b_, u) @ u_ >> self.inside >> braid(u, b @ a_) @ u_\
            if left else a @ braid(b_, u @ u_) >> self.inside >> b @ braid(
                u @ u_, a_)
        return type(self)(inside.trace(len(u @ u_)), dom, cod)

    def split_memory(
            self, n: int | tuple[int, int] | None = None,
            left: bool = False, *,
            dom: Ty | None = None, cod: Ty | None = None, mem: Ty | None = None
            ) -> tuple[Ty, Ty, Ty]:
        """
        The domain, codomain and memory of a trace, read off either form of
        :meth:`~discopy.abc.FeedbackCategory.feedback` with :meth:`Ty.split`,
        since an integer type is not a sequence: ``n`` counts the atoms of
        each half, or one number per half, one by default, and the memory is
        ``mem``, or what ``cod`` leaves of the codomain.

        Example
        -------
        >>> from discopy.compact import Ty as T, Box, Diagram as D
        >>> a, a_, u, u_ = map(T, ["a", "a'", "u", "u'"])
        >>> A, U = Ty[T](a, a_), Ty[T](u, u_)
        >>> box = Box("f", a @ u @ u_ @ a_, a @ u @ u_ @ a_)
        >>> f = Int(D)(box, A @ U, A @ U)
        >>> assert f.split_memory() == f.split_memory(mem=U) == (A, A, U)
        >>> assert f.trace(mem=U) == f.trace() == f.feedback(cod=A)
        """
        if n is not None and (dom, cod, mem) != (None, None, None):
            raise TypeError(messages.FEEDBACK_FORMS)
        if mem is not None:
            n = self.memory_size(mem)
        elif cod is not None:
            n = tuple(  # ty: ignore[invalid-assignment]
                len(x) - len(y) for x, y in zip(self.cod, cod))
        (rest_dom, _), (rest_cod, traced) = (
            x.split(1 if n is None else n, left)[::-1] if left
            else x.split(1 if n is None else n, left)
            for x in (self.dom, self.cod))
        return (rest_dom if dom is None else dom,
                rest_cod if cod is None else cod,
                traced if mem is None else mem)

    def memory_size(self, mem: Ty) -> tuple[int, int]:
        """
        The number of atoms of each half of a memory, as :meth:`trace`
        counts them.

        Parameters:
            mem : The memory.
        """
        return tuple(map(len, mem))  # ty: ignore[invalid-return-type]

    @classmethod
    def twist(cls, dom: Ty) -> Ribbon:
        """
        The twist of an integer type is the trace of its braid, as in
        :mod:`~discopy.ribbon`.

        Parameters:
            dom : The integer type to twist.

        Example
        -------
        >>> X = Ty("X")
        >>> assert Ribbon.twist(X).dom == X == Ribbon.twist(X).cod
        """
        return cls.braid(dom, dom).trace(
            tuple(map(len, dom)))  # ty: ignore[invalid-argument-type]

    def curry(self, n: int | tuple[int, int] = 1, left: bool = True
              ) -> Ribbon:
        """
        The currying of an integer diagram is given by caps, as in any rigid
        category, over the last ``n`` atoms of each half of its domain, or the
        first when not ``left``.

        Parameters:
            n : The number of atoms of each half to curry, or one number per
                half.
            left : Whether to curry on the left or right.

        Example
        -------
        >>> from discopy.compact import Ty as T, Box, Diagram as D
        >>> x, x_, y, y_ = map(T, ["x", "x'", "y", "y'"])
        >>> X, Y = Ty[T](x, x_), Ty[T](y, y_)
        >>> f = Int(D)(Box("f", x @ y_, y @ x_), X, Y)
        >>> assert f.curry().dom == Ty[T]() and f.curry().cod == Y @ -X
        >>> assert f.curry().uncurry().inside.to_hypergraph()\\
        ...     == f.inside.to_hypergraph()
        """
        base, exponent = self.dom.split(n) if left\
            else self.dom.split(n, left=True)[::-1]
        if not exponent:
            return self
        if left:
            return base @ self.caps(exponent, -exponent) >> self @ -exponent
        return self.caps(-exponent, exponent) @ base >> -exponent @ self

    def base_and_exponent(self, n: int | tuple[int, int], left: bool
                          ) -> tuple[Ty, Ty]:
        """
        The base and exponent that :meth:`uncurry` evaluates, read off the
        codomain where the exponent comes dualised, i.e. with its halves
        exchanged.

        Parameters:
            n : The number of atoms of each half of the exponent, or one
                number per half.
            left : Whether to uncurry on the left or right.
        """
        n = n if isinstance(n, int) else n[::-1]
        base, exponent = self.cod.split(n) if left\
            else self.cod.split(n, left=True)[::-1]
        return base, -exponent

    def uncurry(self, n: int | tuple[int, int] = 1, left: bool = True
                ) -> Ribbon:
        """
        The uncurrying of an integer diagram is its evaluation, as in any
        rigid category, over the exponent at the end of its codomain, or at
        the start when not ``left``.

        Parameters:
            n : The number of atoms of each half of the exponent, or one
                number per half.
            left : Whether to uncurry on the left or right.
        """
        base, exponent = self.base_and_exponent(n, left)
        if not exponent:
            return self
        return self @ exponent >> self.ev(base, exponent, True) if left\
            else exponent @ self >> self.ev(base, exponent, False)

    def rotate(self, left: bool = False) -> Ribbon:
        """
        The rotation of an integer diagram is its :meth:`transpose`, since it
        has no box to rotate.

        Parameters:
            left : Whether to rotate left or right.
        """
        return self.transpose(left)

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))
    conjugate = pivotal.Diagram.conjugate
    boxes = property(lambda self: self.inside.boxes)
    to_drawing = lambda self: self.inside.to_drawing()


class Compact(Ribbon, CompactCategory):
    """
    Integer diagrams over a symmetric traced :attr:`natural` category form its
    free compact category :cite:p:`JoyalEtAl96`: the braid of the
    :attr:`natural` category is its own inverse and its twist the identity,
    so that it needs neither a dagger nor a twist.

    Example
    -------
    The category of boolean matrices with the direct sum has a trace given
    by reflexive transitive closure. We can use it to check the snake
    equations:

    >>> from discopy.abc import Nat
    >>> from discopy.matrix import Matrix
    >>> T, D = Ty[Nat], Compact[Matrix[bool]]
    >>> two = T(Nat(2), Nat(2))
    >>> assert D.id(two).transpose()\\
    ...     == D.id(two)\\
    ...     == D.id(two).transpose(left=True)

    Python functions with tuples as tensor have neither dagger nor twist,
    their integer diagrams are the lenses of :mod:`~discopy.lens`:

    >>> from discopy.python import Function
    >>> R = Ty[Function.ob]((float, ), (float, ))
    >>> inside = Function(
    ...     lambda a, da: (a * a, 2 * a * da), (float, float), (float, float))
    >>> square = Int(Function)(inside, R, R)
    >>> assert (square @ square).inside(2., 3., 1., 1.) == (4., 9., 6., 4.)
    >>> assert (square >> square).dom == R == (square >> square).cod
    """
    @classmethod
    def checked_params(cls) -> tuple:
        """
        The free traced symmetric and compact categories, the default
        :attr:`natural` category and the one of the drawings.
        """
        return (cls.natural, compact.Diagram)

    natural = traced.Diagram

    @classmethod
    def natural_braid(
            cls, left: Ribbon.natural.ob, right: Ribbon.natural.ob,
            inverse: bool = False) -> Ribbon.natural:
        """
        The swap of the :attr:`natural` category, the other way around for
        its inverse.

        Parameters:
            left : The natural type on the left of the swap.
            right : The natural type on the right of the swap.
            inverse : Whether to take the inverse, from ``right @ left``.
        """
        return cls.natural.braid(*(right, left) if inverse else (
            left, right))  # ty: ignore[invalid-return-type]

    @classmethod
    def natural_twist(cls, dom: Ribbon.natural.ob, inverse: bool = False
                      ) -> Ribbon.natural:
        """
        The identity of the :attr:`natural` category, the twist of a
        symmetric category.

        Parameters:
            dom : The natural type to twist.
            inverse : Whether to take the inverse twist, the same.
        """
        # pylint: disable-next=unused-argument  # the twist is self-inverse
        return cls.natural.id(dom)

    @classmethod
    def twist(cls, dom: Ty) -> Ribbon:
        """
        The twist of an integer type, the identity.

        Parameters:
            dom : The integer type to twist.

        Example
        -------
        >>> from discopy import compact
        >>> X = Ty[compact.Ty]("x")
        >>> assert Int(compact.Diagram).twist(X)\\
        ...     == Int(compact.Diagram).id(X)
        """
        return cls.id(dom)

    @classmethod
    def swap(cls, left: Ty, right: Ty) -> Ribbon:
        """
        The swap of integer diagrams, their braid.

        Parameters:
            left : The object on the left of the swap.
            right : The object on the right of the swap.

        Example
        -------
        >>> from discopy.compact import Ty as T, Diagram as D
        >>> x, y = Ty[T]("x", "u"), Ty[T]("y", "v")
        >>> assert Int(D).swap(x, y) == Int(D).braid(x, y)
        """
        return cls.braid(left, right)

    @classmethod
    def permutation(cls, xs: Sequence[int], doms: Sequence[Ty]) -> Ribbon:
        xs = finset.Permutation(xs, len(doms))
        dom = cls.ob.tensor(*doms) if doms else cls.ob.unit()
        if xs.is_identity:
            return cls.id(dom)

        base = cls.natural
        positive = [ob.positive for ob in doms]
        negative = [doms[i].negative for i in reversed(xs)]
        inside = (
            base.permutation(xs, positive) @
            base.permutation(xs.rotate(), negative)
        )
        cod = cls.ob.tensor(*(doms[i] for i in xs)) if doms else cls.ob.unit()
        return cls(inside, dom, cod)


@dataclass
class Semicompact[natural](MonoidalCategory, TestableGeneric):
    """
    The geometry of delayed interaction: the Int construction with feedback
    in place of the trace, over a symmetric feedback :attr:`natural`
    category. A morphism from ``(x, x_)`` to ``(y, y_)`` is a ``forward`` leg
    ``x @ memory.delay() -> y @ residual`` and a ``backward`` leg
    ``residual @ y_ -> x_ @ memory``: the residual goes from the forward leg
    to the backward one at once, as in a lens of :mod:`~discopy.lens`, and
    the memory from the backward leg to the forward one a time step later.

    Parameters:
        dom (Pair) : The domain of the morphism.
        cod (Pair) : The codomain of the morphism.
        forward (natural) : The forward leg.
        backward (natural) : The backward leg.
        residual (natural.ob) : The residual, empty by default.
        memory (natural.ob) : The memory, empty by default.

    Note
    ----
    This is a compact semicategory, the structure of
    ``discolean/DisCoLean/Feedback/Compact.lean``, with the natural category
    both positive and negative:

    - :meth:`positive` embeds the natural category and :meth:`negative` its
      opposite. The half-delay from positive to negative is the identity of
      the natural category and the one back its delay, so that either
      composite is the delay.
    - :meth:`cup` goes from ``(x, x)`` to the unit and :meth:`cap` from the
      unit to ``(x.delay(), x)``: the cup turns a wire back at once and the
      cap a time step later. A morphism slides around either, through a
      half-delay.
    - The feedback of the natural category is the loop of a cap and a cup.

    Every pair has an identity, so this is a category, and what is semi is
    its compactness: the snake of a cap and a cup is the wait, from ``x`` to
    its delay, not the identity. Two morphisms are compared by their
    :meth:`comb`, see :meth:`Equation`, so a law holds as far as those of
    feedback do in the natural category: the free diagrams keep the two
    sides of sliding apart.

    Example
    -------
    >>> from discopy.feedback.symmetric import Ty as T, Box, Diagram as D
    >>> x, y, m = map(T, "xym")
    >>> S, id_ = Semicompact[D], Semicompact[D].id
    >>> f = Box("f", x @ m.delay(), y @ m)
    >>> loop = id_(S.ob(x)) @ S.cap(m)\\
    ...     >> id_(S.ob(T(), m)) @ S.positive(f) >> id_(S.ob(y)) @ S.cup(m)
    >>> assert S.Equation(S.positive(f.feedback(mem=m)), loop)

    >>> g = Box("g", x, y)
    >>> assert S.Equation(
    ...     id_(S.ob(x)) @ S.negative(g) >> S.cup(x),
    ...     id_(S.ob(T(), y)) @ S.positive(g) >> S.cup(y))

    >>> snake = id_(S.ob(x)) @ S.cap(x)\\
    ...     >> S.positive(D.swap(x, x.delay())) @ id_(S.ob(T(), x))\\
    ...     >> id_(S.ob(x.delay())) @ S.cup(x)
    >>> assert snake.comb() == D.swap(x, x.delay()).feedback(mem=x)
    """
    @classmethod
    def checked_params(cls) -> tuple:
        """
        None: the free feedback diagrams have no normal form to compare the
        feedback of a :meth:`comb` by yet.
        """
        return ()

    natural = traced.Diagram
    ob = classproperty(lambda cls: Pair[cls.natural.ob])

    dom: ob  # ty: ignore[invalid-type-form]
    cod: ob  # ty: ignore[invalid-type-form]
    forward: natural
    backward: natural
    residual: natural.ob = None  # ty: ignore[invalid-assignment]
    memory: natural.ob = None  # ty: ignore[invalid-assignment]

    @classmethod
    def Equation(cls, *terms: Semicompact) -> AbstractEquation:
        """
        The equation of a law, compared by the boundary of its terms and
        their :meth:`comb` up to the equation of the :attr:`natural`
        category, whatever their residual and their memory.
        """
        return Equation(*terms, up_to=lambda term: (
            term.dom, term.cod, quotient(cls.natural, term.comb())))

    def __post_init__(self):
        unit = self.natural.ob()
        self.residual, self.memory = (
            unit if x is None else x for x in (self.residual, self.memory))
        assert_isinstance(self.dom, self.ob)
        assert_isinstance(self.cod, self.ob)
        (x, x_), (y, y_) = self.dom, self.cod
        equal = self.natural.ob_equation
        for leg, dom, cod in (
                (self.forward, x @ self.delayed(self.memory),
                 y @ self.residual),
                (self.backward, self.residual @ y_, x_ @ self.memory)):
            assert_isinstance(leg, self.natural)
            if not (equal(leg.dom, dom) and equal(leg.cod, cod)):
                raise AxiomError(messages.TYPE_ERROR.format(
                    f"a leg from {dom} to {cod}", f"{leg.dom} -> {leg.cod}"))

    def is_composable(self, other: Semicompact) -> bool:
        """
        Whether two morphisms compose, each half of their common boundary
        compared as the :attr:`natural` category compares its objects, e.g.
        a stream of types up to a number of steps.

        >>> from discopy.feedback.symmetric import Ty as T
        >>> cup, cap = Semicompact.cup(T("x")), Semicompact.cap(T("x"))
        >>> assert cup.is_composable(cap) and not cap.is_composable(cup)
        """
        return all(self.natural.ob_equation(*halves)
                   for halves in zip(self.cod, other.dom))

    @classmethod
    def delayed(cls, dom: natural.ob) -> natural.ob:
        """
        The delay of an object of the :attr:`natural` category.

        >>> from discopy.feedback.symmetric import Ty as T
        >>> assert Semicompact.delayed(T("x")) == T("x").delay()
        """
        return cls.natural.id(dom).delay().dom

    @classmethod
    def id(cls, dom: ob = None  # ty: ignore[invalid-type-form]
           ) -> Semicompact:
        """
        The identity on a pair, with no residual and no memory.

        >>> from discopy.feedback.symmetric import Ty as T, Diagram as D
        >>> X = Pair[T](T("x"), T("x'"))
        >>> assert Semicompact.id(X).comb() == D.id(T("x", "x'"))
        """
        dom = cls.ob() if dom is None else dom
        return cls(dom, dom, *map(cls.natural.id, dom))

    @classmethod
    def positive(cls, forward: natural) -> Semicompact:
        """
        A morphism of the :attr:`natural` category going forward, between
        positive objects.

        >>> from discopy.feedback.symmetric import Ty as T, Box
        >>> f = Box("f", T("x"), T("y"))
        >>> assert Semicompact.positive(f).dom == Pair[T](T("x"))
        >>> assert Semicompact.positive(f).comb() == f
        """
        return cls(cls.ob(forward.dom), cls.ob(forward.cod), forward,
                   cls.natural.id(cls.natural.ob()))

    @classmethod
    def negative(cls, backward: natural) -> Semicompact:
        """
        A morphism of the :attr:`natural` category going backward, between
        negative objects, from its codomain to its domain.

        >>> from discopy.feedback.symmetric import Ty as T, Box
        >>> f = Box("f", T("x"), T("y"))
        >>> assert Semicompact.negative(f).dom == Pair[T](T(), T("y"))
        >>> assert Semicompact.negative(f).comb() == f
        """
        unit = cls.natural.ob()
        return cls(cls.ob(unit, backward.cod), cls.ob(unit, backward.dom),
                   cls.natural.id(unit), backward)

    @classmethod
    def cup(cls, dom: natural.ob) -> Semicompact:
        """
        The cup of an object, from it on both sides to the unit: it goes
        forward into the residual and comes back at once.

        >>> from discopy.feedback.symmetric import Ty as T, Diagram as D
        >>> x = T("x")
        >>> assert Semicompact.cup(x).dom == Pair[T](x, x)
        >>> assert Semicompact.cup(x).comb() == D.id(x)
        """
        identity = cls.natural.id(dom)
        return cls(cls.ob(dom, dom), cls.ob(), identity, identity, dom)

    @classmethod
    def cap(cls, dom: natural.ob) -> Semicompact:
        """
        The cap of an object, from the unit to it on the negative side and
        its delay on the positive one: it goes backward into the memory and
        comes forward a time step later.

        >>> from discopy.feedback.symmetric import Ty as T, Diagram as D
        >>> x = T("x")
        >>> assert Semicompact.cap(x).cod == Pair[T](x.delay(), x)
        >>> assert Semicompact.cap(x).comb()\\
        ...     == D.swap(x, x.delay()).feedback(mem=x)
        """
        delayed, identity = cls.delayed(dom), cls.natural.id
        return cls(cls.ob(), cls.ob(delayed, dom), identity(delayed),
                   identity(dom), memory=dom)

    @unbiased
    def then(self, other: Semicompact) -> Semicompact:
        """
        The composition tensors the residuals and the memories: the forward
        legs compose forward and the backward legs backward.

        Parameters:
            other : The morphism to compose with.

        Example
        -------
        >>> from discopy.feedback.symmetric import Ty as T, Box
        >>> x, x_, y, y_, z, z_, r, s, m, n = map(
        ...     T, ["x", "x'", "y", "y'", "z", "z'", "r", "s", "m", "n"])
        >>> X, Y, Z = Pair[T](x, x_), Pair[T](y, y_), Pair[T](z, z_)
        >>> f = Semicompact(X, Y, Box("f", x @ m.delay(), y @ r),
        ...                 Box("f'", r @ y_, x_ @ m), r, m)
        >>> g = Semicompact(Y, Z, Box("g", y @ n.delay(), z @ s),
        ...                 Box("g'", s @ z_, y_ @ n), s, n)
        >>> assert (f >> g).residual == r @ s and (f >> g).memory == m @ n
        >>> assert (f >> g).backward == r @ g.backward >> f.backward @ n
        >>> (f >> g).draw(doctest="docs/_static/int/semicompact-then.svg")

        .. image:: /_static/int/semicompact-then.svg
            :align: center
        """
        assert_isinstance(other, type(self))
        assert_iscomposable(self, other)
        identity, swap = self.natural.id, self.natural.swap
        delayed, z = self.delayed(other.memory), other.cod.positive
        forward = self.forward @ identity(delayed)\
            >> identity(self.cod.positive) @ swap(self.residual, delayed)\
            >> other.forward @ identity(self.residual)\
            >> identity(z) @ swap(other.residual, self.residual)
        backward = identity(self.residual) @ other.backward\
            >> self.backward @ identity(other.memory)
        return type(self)(
            self.dom, other.cod, forward, backward,
            self.residual @ other.residual, self.memory @ other.memory)

    @unbiased
    def tensor(self, other: Semicompact) -> Semicompact:
        """
        The tensor puts the forward legs side by side and the backward legs
        too, tensoring the residuals and the memories.

        Parameters:
            other : The morphism to tensor with.

        Example
        -------
        >>> from discopy.feedback.symmetric import Ty as T, Box, Diagram as D
        >>> x, y = T("x"), T("y")
        >>> f, g = Box("f", x, y), Box("g", x, y)
        >>> S = Semicompact[D]
        >>> assert (S.positive(f) @ S.negative(g)).comb() == f @ g
        """
        assert_isinstance(other, type(self))
        identity, swap = self.natural.id, self.natural.swap
        (x, x_), (y, y_) = self.dom, self.cod
        (z, z_), (w, w_) = other.dom, other.cod
        forward = identity(x) @ swap(z, self.delayed(self.memory))\
            @ identity(self.delayed(other.memory))\
            >> self.forward @ other.forward\
            >> identity(y) @ swap(self.residual, w) @ identity(other.residual)
        backward = identity(self.residual) @ swap(other.residual, y_)\
            @ identity(w_) >> self.backward @ other.backward\
            >> identity(x_) @ swap(self.memory, z_) @ identity(other.memory)
        return type(self)(
            self.dom @ other.dom, self.cod @ other.cod, forward, backward,
            self.residual @ other.residual, self.memory @ other.memory)

    def comb(self):
        """
        The morphism ``dom.positive @ cod.negative -> cod.positive @
        dom.negative`` of the :attr:`natural` category: the two legs side by
        side, the residual the wire between them and the memory fed back.
        A morphism to the unit is a morphism of the natural category from
        its positive half to its negative one, so that composing with one
        then taking the comb runs a morphism on it.

        >>> from discopy.feedback.symmetric import Ty as T, Box
        >>> x, x_, y, y_, r, m = map(T, ["x", "x'", "y", "y'", "r", "m"])
        >>> f = Semicompact(
        ...     Pair[T](x, x_), Pair[T](y, y_), Box("f", x @ m.delay(), y @ r),
        ...     Box("f'", r @ y_, x_ @ m), r, m)
        >>> assert f.comb().dom == x @ y_ and f.comb().cod == y @ x_
        >>> f.comb().draw(doctest="docs/_static/int/semicompact-comb.svg")

        .. image:: /_static/int/semicompact-comb.svg
            :align: center
        """
        identity, swap = self.natural.id, self.natural.swap
        (x, x_), (y, y_) = self.dom, self.cod
        inside = identity(x) @ swap(y_, self.delayed(self.memory))\
            >> self.forward @ identity(y_) >> identity(y) @ self.backward
        return inside.feedback(dom=x @ y_, cod=y @ x_, mem=self.memory)

    def draw(self, **params):
        """ The drawing of a morphism is that of its :meth:`comb`. """
        return self.comb().draw(**params)


class Functor(cat.Functor):
    """
    The action of the Int construction on a traced functor ``F : C -> D``,
    i.e. the functor ``Int(F) : Int(C) -> Int(D)`` applying ``F`` to both
    halves of a type and to the inside of a diagram.

    Parameters:
        functor : The traced functor ``F`` between balanced traced categories.

    Example
    -------
    >>> from discopy.compact import Ty as T, Box, Diagram as D, Functor as F
    >>> x, y = T("x"), T("y")
    >>> G = F({x: y, y: x}, {Box("f", x, y): Box("g", y, x)}, cod=D)
    >>> f = Int(D)(Box("f", x, y), Ty[T](x), Ty[T](y))
    >>> assert Int(G)(f) == Int(D)(Box("g", y, x), Ty[T](y), Ty[T](x))
    >>> assert Int(G).dom is Int(D) is Int(G).cod
    """
    def __init__(self, functor: cat.Functor):
        assert_isinstance(functor, cat.Functor)
        self.functor = functor
        super().__init__(self, self,
                         dom=Int(functor.dom), cod=Int(functor.cod))

    @classmethod
    def id(cls, dom: type[Ribbon] | None = None) -> Functor:
        """
        The identity on integer diagrams over a free category, the action of
        the identity functor on it.

        Parameters:
            dom : The category of integer diagrams, :class:`Ribbon` by
                default.

        Example
        -------
        >>> from discopy import compact
        >>> X = Ty[compact.Ty]("x")
        >>> I = Functor.id(Int(compact.Diagram))
        >>> assert I(X) == X and I(Int(compact.Diagram).id(X))\\
        ...     == Int(compact.Diagram).id(X)
        """
        natural = (dom or Ribbon).natural
        return cls(natural.Functor.id(natural))

    @unbiased
    def then(self, other: Functor) -> Functor:
        """
        The composition of the actions of two functors, the action of their
        composite: ``Int(F) >> Int(G) == Int(F >> G)``.

        Parameters:
            other : The other functor with which to compose.
        """
        assert_isinstance(other, Functor)
        return type(self)(self.functor.then(other.functor))

    def __call__(self, other):
        if isinstance(other, self.dom.ob):
            return self.cod.ob(*map(self.functor, other))
        if isinstance(other, self.dom):
            return self.cod(self.functor(other.inside),
                            self(other.dom), self(other.cod))
        raise TypeError(messages.TYPE_ERROR.format(
            Ribbon, factory_name(type(other))))

    def __eq__(self, other):
        return type(self) is type(other) and self.functor == other.functor

    def __repr__(self):
        return f"{factory_name(type(self))}({self.functor!r})"

    def to_tree(self) -> dict:
        """
        Serialise the action of a functor as the tree of the functor.

        >>> from discopy.compact import Ty as T, Box, Diagram as D
        >>> from discopy.utils import dumps, loads
        >>> x = T("x")
        >>> F = Int(D.Functor({x: x}, {}, cod=D))
        >>> assert loads(dumps(F)) == F
        """
        return {"factory": factory_name(type(self)),
                "functor": self.functor.to_tree()}

    @classmethod
    def from_tree(cls, tree: dict) -> Functor:
        """ Decode a serialised action of a functor, see :meth:`to_tree`. """
        return cls(from_tree(tree["functor"]))


@overload
def Int(C: cat.Functor) -> Functor: ...


@overload
def Int(C: type) -> type[Ribbon]: ...


def Int(C: type | cat.Functor) -> type[Ribbon] | Functor:
    """
    The Int construction :cite:p:`JoyalEtAl96`: the free compact category
    :class:`Compact` on a symmetric traced category ``C``, or else the free
    ribbon category :class:`Ribbon` on a balanced traced one, with
    :class:`Ty` as objects in both, and its action on a traced functor
    between them, a :class:`Functor`.

    Parameters:
        C : A balanced traced category, i.e. an arrow type, or a
            traced functor between two of them.

    Raises:
        TypeError : When ``C`` is not a balanced traced category, or a
            functor whose domain or codomain is not.

    Example
    -------
    >>> from discopy import compact, ribbon, symmetric
    >>> assert Int(ribbon.Diagram) is Ribbon[ribbon.Diagram]
    >>> assert Int(compact.Diagram) is Compact[compact.Diagram]
    >>> Int(symmetric.Diagram)
    Traceback (most recent call last):
    ...
    TypeError: symmetric.Diagram is not a balanced traced category.
    >>> Int(symmetric.Functor({}, {}, cod=compact.Diagram))
    Traceback (most recent call last):
    ...
    TypeError: symmetric.Diagram is not a balanced traced category.
    """
    if isinstance(C, cat.Functor):
        return Functor(C)
    if isinstance(C, type) and issubclass(C, TracedCategory):
        if issubclass(C, SymmetricCategory):
            return Compact[C]
        if issubclass(C, BalancedCategory):
            return Ribbon[C]
    raise TypeError(messages.NOT_BALANCED_TRACED.format(
        factory_name(C) if isinstance(C, type) else C))


Id = Ribbon.id

for name in (
        "trace_dinaturality_left", "trace_dinaturality_right",
        "trace_iteration_left", "trace_iteration_right",
        "trace_naturality_left", "trace_naturality_right",
        "currying_eta_left", "currying_eta_right",
        "currying_naturality_left", "currying_naturality_right",
        "joining", "tightening", "sliding",
        "strength", "feedback_right", "trace_left",
        "trace_right", "curry_left", "curry_right", "trace_duals"):
    setattr(Ribbon, name, getattr(RibbonCategory, name).inapplicable(
        messages.PAIR_LENGTH))
for name in (
        "currying_symmetry", "exponential_symmetry_left",
        "exponential_symmetry_right"):
    setattr(Compact, name, getattr(CompactCategory, name).inapplicable(
        messages.PAIR_LENGTH))

Compact[compact.Diagram].dagger_involution_rigid\
    = DaggerMonoidalCategory.dagger_involution.weaken(within=RigidCategory)
Compact[compact.Diagram].dagger_contravariance_rigid\
    = DaggerMonoidalCategory.dagger_contravariance.weaken(within=RigidCategory)
Compact[compact.Diagram].dagger_monoidality_symmetric\
    = DaggerMonoidalCategory.dagger_monoidality.weaken(
        within=SymmetricCategory)


@category
class Net(compact.Diagram):
    """
    An interaction net :cite:p:`Lafont97` is a compact diagram whose boxes
    are :class:`Agent`, wired by cups, caps and swaps, with no spiders.

    Wires are typed: an agent with principal port ``A`` meets one with
    principal port ``A.r`` on a cup, and the two make an active pair.

    Parameters:
        inside (compact.Layer) : The layers of the net.
        dom (compact.Ty) : The domain of the net, i.e. its input.
        cod (compact.Ty) : The codomain of the net, i.e. its output.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma, gamma_r = Agent("γ", A @ A, A), Agent("γ", A.r @ A.r, A.r)
    >>> pair = gamma @ gamma_r >> Net.cups(A, A.r)
    >>> assert isinstance(pair, Net) and pair.cod == compact.Ty()
    >>> assert pair.to_hypergraph().to_diagram().boxes[:2] == [
    ...     gamma, gamma_r]
    """
    ob = compact.Ty
    Trace = classmethod(compact.Diagram.dual_trace.__func__)

    @classmethod
    def environment(cls) -> dict:
        """
        The namespace of a compact diagram, with ``Id`` and ``Ty`` those of a
        net rather than those of :class:`Ribbon`, which this module binds.

        >>> X = compact.Ty("X")
        >>> assert eval(str(Net.id(X)), Net.str_environment(Net.id(X)))\\
        ...     == Net.id(X)
        """
        return {**super().environment(), "Id": cls.id, "Ty": compact.Ty}

    @classmethod
    def strategy(cls, *, dom=None, cod=None, **params):
        """
        Generate nets of the :func:`combinators` on one wire, typed or
        self-dual, each agent upright or upside down and each duplicator
        labelled or not, their ports wired at random: any two on a self-dual
        wire, an output to an input otherwise, with free ports to even them
        out, and one box on each layer. Given a ``dom`` or a ``cod``, the
        free ports end on erasers and each wire of the boundary on one of
        its own.

        Parameters:
            dom : The domain of the net, drawn if None.
            cod : The codomain of the net, drawn if None.
            params : Ignored, the matrix passes those of a diagram.

        Example
        -------
        >>> from hypothesis import find
        >>> net = find(Net.strategy(), lambda net: len(net.boxes) > 2)
        >>> assert isinstance(net, Net)
        >>> X, Y = compact.Ty("X"), compact.Ty("Y")
        >>> net = find(Net.strategy(dom=X, cod=Y.r), lambda net: True)
        >>> assert (net.dom, net.cod) == (X, Y.r)
        """
        # pylint: disable=unused-argument  # a net is drawn the same way
        from hypothesis import strategies as st

        def erasers(typ: compact.Ty, upside_down: bool) -> Net:
            return cls.id().tensor(*(
                Agent("ε", compact.Ty(), x)[::-1 if upside_down else 1]
                for x in typ))

        @st.composite
        def graphs(draw) -> hypergraph.Hypergraph:
            typ = draw(st.sampled_from(
                [compact.Ty("x"), compact.Ty(frobenius.Wire("x"))]))
            self_dual = typ.r == typ
            cells = draw(st.lists(st.tuples(
                st.sampled_from("γδε"), st.sampled_from([None, 0, 1]),
                st.booleans()), max_size=10))
            boxes, ends = [], []
            for j, (name, label, dagger) in enumerate(cells):
                agent = Agent(name, typ ** (0 if name == "ε" else 2), typ,
                              data=label if name == "δ" else None)
                boxes.append(agent[::-1] if dagger else agent)
                ends.append(((j, int(not dagger), 0), not dagger))
                ends += [((j, int(dagger), i), dagger)
                         for i in range(len(agent.dom))]
            extra = draw(st.integers(0, 2))
            outputs = [end for end, out in ends if out or self_dual]
            inputs = [end for end, out in ends if not out and not self_dual]
            n_dom = 0 if self_dual\
                else extra + max(0, len(inputs) - len(outputs))
            n_cod = 2 * extra + len(outputs) % 2 if self_dual\
                else extra + max(0, len(outputs) - len(inputs))
            outputs += [("dom", i) for i in range(n_dom)]
            inputs += [("cod", i) for i in range(n_cod)]
            if self_dual:
                ends = draw(st.permutations(outputs + inputs))
                wires = list(zip(ends[::2], ends[1::2]))
            else:
                wires = list(zip(outputs, draw(st.permutations(inputs))))
            boundary = {"dom": [0] * n_dom, "cod": [0] * n_cod}
            box_wires = [[[0] * len(b.dom), [0] * len(b.cod)] for b in boxes]
            for spider, wire in enumerate(wires):
                for end in wire:
                    if end[0] in boundary:
                        boundary[end[0]][end[1]] = spider
                    else:
                        box_wires[end[0]][end[1]][end[2]] = spider
            return hypergraph.Hypergraph[cls](  # ty: ignore[invalid-type-form]
                typ ** n_dom, typ ** n_cod, tuple(boxes), (
                    tuple(boundary["dom"]), tuple(
                        (tuple(d), tuple(c)) for d, c in box_wires),
                    tuple(boundary["cod"])),
                (typ, ) * (len(wires) + draw(st.integers(0, 1))))

        nets = graphs().map(
            lambda graph: cast(Net, graph.to_diagram().to_staircases()))
        if dom is None and cod is None:
            return nets
        dom, cod = (compact.Ty() if x is None else x for x in (dom, cod))
        return nets.map(lambda net: erasers(dom, True) @ (
            erasers(net.dom, False) >> net >> erasers(net.cod, True))
            @ erasers(cod, False))

    @axiom
    def strong_confluence(cls, net: Self) -> Equation:
        """
        Lafont's strong confluence :cite:p:`Lafont97`: any two active pairs
        of a net, rewritten one after the other, give the same net in either
        order, up to its :meth:`to_hypergraph`, so that every reduction to a
        normal form takes the same number of steps.

        It is checked for the :func:`combinators`, and Lafont's proof holds
        for any :data:`System` that rewrites ``α >> β.dagger()`` and
        ``β >> α.dagger()`` alike: two active pairs share no agent, and the
        rule of each is the same whichever goes first.
        """
        graph = net.to_hypergraph()
        probe = Rewriter(graph)
        spiders = [spider for spider in range(graph.n_spiders)
                   if probe.redex(combinators, spider) is not None]

        def rewrite(*spiders: int) -> hypergraph.Hypergraph:
            rewriter = Rewriter(graph)
            for spider in map(rewriter.find, spiders):
                pair, rule = cast(tuple, rewriter.redex(combinators, spider))
                rewriter.step(spider, pair, rule)
            return rewriter.to_hypergraph()
        pairs = list(combinations(spiders, 2))
        return Equation(tuple(rewrite(s, t) for s, t in pairs),
                        tuple(rewrite(t, s) for s, t in pairs))

    def reduce(self, system: System, max_steps: int | None = None) -> Net:
        """
        Rewrite the active pairs of a net with an interaction
        :data:`System` until none is left, in place on its hypergraph with
        a :class:`Rewriter`: each step costs the size of its rule.

        Parameters:
            system : The rules of the active pairs.
            max_steps : How many steps to take at most, unbounded if None.

        Raises:
            RuntimeError : If ``max_steps`` steps leave an active pair.

        Example
        -------
        Lafont's :cite:p:`Lafont97` Fig. 11 reduces to two wires in five
        steps. Its combinators are untyped, i.e. their wire is self-dual: a
        :class:`~discopy.frobenius.Wire` in a compact type, with no spiders.

        >>> from discopy import frobenius
        >>> x = compact.Ty(frobenius.Wire("x"))
        >>> gamma, delta = Agent("γ", x @ x, x), Agent("δ", x @ x, x)
        >>> fig11 = (Net.caps(x, x) >> delta[::-1] @ delta[::-1]
        ...     >> x @ Net.cups(x, x) @ x >> gamma[::-1].transpose()
        ...     >> delta[::-1] >> gamma[::-1] @ gamma[::-1])
        >>> assert fig11.reduce(combinators).to_hypergraph()\\
        ...     == (Net.caps(x, x) @ Net.caps(x, x)).to_hypergraph()
        >>> fig11.reduce(combinators, max_steps=4)
        Traceback (most recent call last):
         ...
        RuntimeError: Exceeded 4 reduction steps.
        """
        rewriter = Rewriter(self.to_hypergraph())
        rewriter.interact(system, max_steps)
        return cast(Net, rewriter.to_hypergraph().to_diagram())

    def reduction(self, system: System) -> rewrite.Rewrite:
        """
        The rewrite of the net to its normal form under ``system``, one
        :class:`Interaction` at a time, each of the first agent in an active
        pair, see :meth:`Interaction.at`. It runs for ever when the net
        has no normal form.

        Parameters:
            system : The interaction system.

        Raises:
            AxiomError : When a layer has more than one box, e.g. after
                :meth:`foliation`, rather than miss an active pair.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
        >>> epsilon = Agent("ε", compact.Ty(), A)
        >>> net = epsilon @ epsilon >> gamma >> delta[::-1]
        >>> reduction = net.reduction(combinators)
        >>> print(reduction.cod)
        ε >> A @ ε >> A @ A @ ε >> A @ A @ A @ ε \
>> Permutation(A @ A @ A @ A, [0, 2, 1, 3]) >> γ @ A @ A >> A @ γ
        >>> for step in reduction.inside: print(*step.steps)
        Interaction(γ, δ)
        Interchange(ε, ε, left=True)
        Interaction(ε, δ)
        Interchange(ε, ε)
        Interchange(ε, ε)
        Interaction(ε, δ)
        """
        result = self.Rewrite.id(self)
        while True:
            if any(len(layer.boxes) != 1 for layer in result.cod.inside):
                raise AxiomError(messages.NOT_ONE_BOX_EACH.format(result.cod))
            for i in range(len(result.cod)):
                try:
                    result >>= Interaction.at(result.cod, i, system)
                    break
                except AxiomError:
                    continue
            else:
                return result


@Net.extend
class Box(compact.Box, Net):
    """
    A box in an interaction net: an :class:`Agent`, or a cup, a cap or a
    swap wiring agents together.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma = Agent("γ", A @ A, A)
    >>> assert all(isinstance(box, Box) for box in (
    ...     gamma @ A.r >> Net.cups(A, A.r)).boxes)
    """


class Agent(Box):
    """
    An agent is a box with one principal port and its auxiliary ports: the
    principal port is its one output, and its auxiliary ports its domain.
    Its dagger and its rotations turn it upside down, with the principal
    port as its one input, so that an agent and the dagger of one whose
    principal ports are the same wire make an active pair, ``α >> β``.
    A label, e.g. the index of a duplicator, is its ``data``.

    Parameters:
        name : The symbol of the agent, e.g. ``"γ"``.
        dom : The auxiliary ports, or the principal port upside down.
        cod : The principal port, or the auxiliary ports upside down.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma, delta_0 = Agent("γ", A @ A, A), Agent("δ", A @ A, A, data=0)
    >>> assert (gamma >> delta_0.dagger()).boxes == [gamma, delta_0[::-1]]
    >>> assert delta_0[::-1][::-1] == delta_0 == delta_0.r.l
    >>> assert len(delta_0.r.dom) == 1 and len(delta_0.r[::-1].cod) == 1
    >>> Agent("f", A, A @ A)
    Traceback (most recent call last):
     ...
    ValueError: Agent has one principal port, got A @ A.
    """
    def __init__(self, name: str, dom: compact.Ty, cod: compact.Ty,
                 **params):
        super().__init__(name, dom, cod, **params)
        port = dom if self.is_upside_down else cod
        if len(port) != 1:
            raise ValueError(
                f"{type(self).__name__} has one principal port, got {port}.")

    @property
    def is_upside_down(self) -> bool:
        """
        Whether the principal port is the input, i.e. the agent is a dagger
        or an odd rotation of one with its principal port as output.

        >>> A = compact.Ty("A")
        >>> gamma = Agent("γ", A @ A, A)
        >>> assert gamma[::-1].is_upside_down and gamma.r.is_upside_down
        >>> assert not gamma.is_upside_down and not gamma.r.r.is_upside_down
        """
        return bool(self.is_dagger) != bool(self.z % 2)


@Net.extend
class Cup(compact.Cup, Box):  # ty: ignore[inconsistent-mro]
    """
    A cup in an interaction net, where two principal ports meet.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> assert Net.cups(A, A.r).boxes == [Cup(A, A.r)]
    """


@Net.extend
class Cap(compact.Cap, Box):  # ty: ignore[inconsistent-mro]
    """
    A cap in an interaction net.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> assert Net.caps(A.r, A).boxes == [Cap(A.r, A)]
    """


@Net.extend
class Permutation(compact.Permutation, Box):
    """
    A permutation in an interaction net.

    Example
    -------
    >>> A, B = compact.Ty("A"), compact.Ty("B")
    >>> assert Net.permutation([1, 0], A @ B).cod == B @ A
    """


@Net.extend
class Swap(  # ty: ignore[inconsistent-mro]
        Permutation, compact.Swap, BinaryBoxConstructor, Box):
    """
    A swap in an interaction net.

    Example
    -------
    >>> A, B = compact.Ty("A"), compact.Ty("B")
    >>> assert Net.swap(A, B) == Swap(A, B)
    """


@Net.extend
class Brauer(compact.Brauer, Box):
    """
    An oriented Brauer diagram in an interaction net: its plumbing of cups,
    caps and swaps, fused into one layer by its foliation.

    Example
    -------
    >>> X, Y = compact.Ty("X"), compact.Ty("Y")
    >>> crossed = Cup(X, X.r) @ Y >> Cap(X, X.r) @ Y >> X @ Swap(X.r, Y)
    >>> brauer = crossed.foliation().inside[0][0]
    >>> assert isinstance(brauer, Brauer) and brauer == Brauer(
    ...     X @ X.r @ Y, X @ Y @ X.r, [(0, 1), (2, 4), (3, 5)])
    """


System = Callable[[Agent, Agent], "Net | None"]
"""
An interaction system :cite:p:`Lafont97`: a function from a pair of agents
``alpha: X -> A`` and ``beta: Y -> A`` with the same principal port to the
net ``X -> Y`` that rewrites their active pair ``alpha >> beta.dagger()``,
or ``None`` when they do not interact, e.g. :func:`combinators`.
"""


def combinators(alpha: Agent, beta: Agent) -> Net | None:
    """
    The symmetric interaction combinators :cite:p:`Lafont97`, an
    interaction :data:`System` on agents named ``γ``, ``δ`` and ``ε``, with
    a label as ``data``, e.g. the index of a duplicator ``δ``, and every
    port of the same type.

    Two agents with the same name and the same data annihilate, wiring the
    auxiliary ports of one to those of the other, and any other two commute:
    a copy of each goes on every auxiliary port of the other.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
    >>> epsilon = Agent("ε", compact.Ty(), A)
    >>> assert combinators(gamma, gamma) == Net.id(A @ A)
    >>> assert combinators(gamma, delta).to_hypergraph() == (
    ...     delta[::-1] @ delta[::-1] >> A @ Net.swap(A, A) @ A
    ...     >> gamma @ gamma).to_hypergraph()
    >>> assert combinators(gamma, epsilon) == epsilon[::-1] @ epsilon[::-1]
    >>> assert combinators(gamma, Agent("f", A, A)) is None

    Each rule is parallel to its active pair, so it is a double-pushout
    rule of :class:`~discopy.hypergraph.Hypergraph`, which rewrites a net
    to its normal form:

    >>> agents = gamma, delta, epsilon
    >>> rules = [((a >> b[::-1]).to_hypergraph(),
    ...           combinators(a, b).to_hypergraph())
    ...          for a in agents for b in agents]
    >>> net = epsilon @ epsilon >> gamma >> delta[::-1]
    >>> assert net.to_hypergraph().normal_form(*rules)\\
    ...     == (epsilon @ epsilon @ epsilon @ epsilon
    ...         >> gamma @ gamma).to_hypergraph()
    """
    if {alpha.name, beta.name} - set("γδε"):
        return None
    if (alpha.name, alpha.data) == (beta.name, beta.data):
        return Net.id(alpha.dom)
    m, n = len(alpha.dom), len(beta.dom)
    return Net.id().tensor(*m * [beta.dagger()])\
        >> Net.permutation(
            [i * n + j for j in range(n) for i in range(m)], beta.dom ** m)\
        >> Net.id().tensor(*n * [alpha])


def invariance(left: str, right: str, data=None) -> Axiom:
    """
    Prop. 5 (iv) of :cite:t:`Lafont97` on the rule of an active pair of
    :func:`combinators`, named ``left`` and ``right``, the latter with label
    ``data``: the :class:`Execution` of the pair and of the net it reduces
    to send every :class:`Token` the same way.

    >>> law = invariance("γ", "δ").bind(Token)
    >>> assert law(Token({("δ", None): (0, )}))
    """
    A = compact.Ty("A")
    alpha, beta = (Agent(name, compact.Ty() if name == "ε" else A @ A, A,
                         data=label)
                   for name, label in ((left, None), (right, data)))

    @axiom
    def law(cls, token: Self  # ty: ignore[invalid-type-form]
            ) -> Equation[tuple]:
        """ The execution is invariant under a rule of the combinators. """
        # pylint: disable=unused-argument  # the same law on every class
        F = Execution()
        sides = F(alpha >> beta.dagger()), F(combinators(alpha, beta))
        return Equation(*(tuple(
            side.inside(token, entry) for entry in range(len(side.inside.dom)))
            for side in sides))
    return law


@dataclass(eq=True)
class Token(Testable):
    """
    The token of Lafont's execution :cite:p:`Lafont97`, Section 3.1: a
    stack of auxiliary ports for each kind of agent, i.e. each pair of a
    name and a label, the pair ``(u, v)`` of the ``γ``-stack and the
    ``δ``-stack for the combinators. Its top is the last port, and an
    empty stack is no stack at all.

    Parameters:
        stacks : The stacks by ``(name, data)``.

    Example
    -------
    >>> token = Token({("γ", None): (0, 1)}).push(("δ", None), 1)
    >>> assert token == eval(repr(token))
    >>> assert token.pop(("γ", None)) == (1, Token({
    ...     ("γ", None): (0, ), ("δ", None): (1, )}))
    >>> assert token.pop(("ε", None)) is None

    Its laws are Prop. 5 (iv) of :cite:t:`Lafont97`: the :class:`Execution`
    of a net is invariant under reduction. As it is a functor, it suffices
    to check that it is for each rule of the :func:`combinators`, on each
    token, e.g. a ``γ`` meeting a ``δ``:

    >>> assert Token.invariance_gamma_delta(Token({("γ", None): (1, )}))
    """
    stacks: dict

    def __init__(self, stacks: dict | None = None):
        self.stacks = {
            key: tuple(stack) for key, stack in (stacks or {}).items()
            if stack}

    def push(self, key: tuple, port: int) -> Token:
        """ The token with ``port`` pushed on the stack of ``key``. """
        return type(self)(
            self.stacks | {key: self.stacks.get(key, ()) + (port, )})

    def pop(self, key: tuple) -> tuple[int, Token] | None:
        """ The top of the stack of ``key`` and the token without it, or
        ``None`` when the stack is empty. """
        stack = self.stacks.get(key, ())
        if not stack:
            return None
        return stack[-1], type(self)(self.stacks | {key: stack[:-1]})

    @classmethod
    def strategy(cls, keys: tuple = (
            ("γ", None), ("δ", None), ("δ", 1)), width: int = 2):
        """
        Generate the tokens of the combinators: a stack for each of the
        ``keys``, of auxiliary ports below ``width``.
        """
        from hypothesis import strategies as st
        stack = st.lists(st.integers(0, width - 1), max_size=3).map(tuple)
        return st.fixed_dictionaries(dict.fromkeys(keys, stack)).map(cls)

    invariance_gamma_gamma = invariance("γ", "γ")
    invariance_delta_delta = invariance("δ", "δ")
    invariance_epsilon_epsilon = invariance("ε", "ε")
    invariance_gamma_delta = invariance("γ", "δ")
    invariance_gamma_epsilon = invariance("γ", "ε")
    invariance_delta_epsilon = invariance("δ", "ε")
    invariance_delta_labels = invariance("δ", "δ", data=1)


class Execution(compact.Functor):
    """
    Lafont's execution :cite:p:`Lafont97`, i.e. the token machine of
    interaction nets: the compact functor into the :func:`Int` construction
    of partial functions, i.e. of
    :class:`Channel[Maybe] <discopy.kleisli.additive.Channel>`, sending
    each wire to a pair of :class:`Token`, one for each way it goes.

    A token that enters an agent through an auxiliary port pushes the port
    on its stack and exits through the principal port, one that enters
    through the principal port pops the port to exit through, and stops if
    its stack is empty, or if the port is none of the agent's, e.g. at
    ``ε``. The execution of a net is the partial function from the free
    port a token enters through, and the token, to those it exits with,
    traced along the wires inside.

    Example
    -------
    Lafont's Fig. 11 reduces to two wires, which its execution computes
    without reducing it, here with the types of a compact diagram:

    >>> A = compact.Ty("A")
    >>> gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
    >>> delta_r, gamma_t = Agent("δ", A.r @ A.r, A.r), Agent("γ", A @ A.r, A)
    >>> net = Net.caps(A, A.r) >> delta[::-1] @ delta_r[::-1]\\
    ...     >> A @ Net.cups(A, A.r) @ A.r\\
    ...     >> gamma_t >> delta[::-1] >> gamma[::-1] @ gamma[::-1]
    >>> F = Execution()
    >>> assert F(net).dom == F(compact.Ty()) and F(net).cod == F(A) ** 4

    The token entering the last port with no stack exits through the third,
    and the one entering the second exits through the first:

    >>> from discopy.kleisli.additive import Tagged
    >>> assert F(net).inside(Token(), 0) == Tagged(Token(), 2)
    >>> assert F(net).inside(Token(), 2) == Tagged(Token(), 0)

    Note
    ----
    The execution of a net whose token runs forever, e.g. through an agent
    with its principal port on one of its auxiliary ports, does not return.
    """
    def __init__(self):
        cod = Int(Channel[Maybe])  # ty: ignore[invalid-type-form]
        port = cod.ob(*2 * [cod.natural.ob(Token)])
        super().__init__(ob_map=lambda _: port, ar_map=self.agent, cod=cod)

    def agent(self, box: Agent):
        """
        The token machine of an agent: the partial function from the port a
        token enters through to the one it exits through, see
        :class:`Execution`.

        >>> A = compact.Ty("A")
        >>> gamma = Agent("γ", A @ A, A)
        >>> F = Execution()
        >>> assert F(gamma).inside(Token(), 0).value == Token({
        ...     ("γ", None): (0, )})
        >>> assert F(gamma).inside(Token(), 2) is None
        >>> assert F(gamma).inside(Token({("γ", None): (-1, )}), 2) is None

        A rotated agent is the rotation of its token machine, its ports
        keeping their names, e.g. ``gamma.r`` has its principal port first:

        >>> assert F(gamma.r).inside(Token(), 0) is None
        >>> assert F(gamma.r).inside(Token(), 1).value == Token({
        ...     ("γ", None): (0, )})
        """
        n, m, key = len(box.dom), len(box.cod), (box.name, box.data)
        ports = [("dom", i) for i in range(n)]\
            + [("cod", m - 1 - j) for j in range(m)]
        principal = ("dom", 0) if box.is_dagger else ("cod", 0)
        auxiliary = "cod" if box.is_dagger else "dom"

        def tag(side: str, i: int) -> int:
            return i if side == "cod" else m + n - 1 - i

        def inside(token: Token, entry: int = 0):
            side, i = ports[entry]
            if (side, i) != principal:
                token, out = token.push(key, i), tag(*principal)
            else:
                popped = token.pop(key)
                if popped is None or not 0 <= popped[0] < n + m - 1:
                    return None
                i, token = popped
                out = tag(auxiliary, i)
            return token if n + m == 1 else Tagged(token, out)
        X = self.cod.natural.ob(Token)
        return self.cod(self.cod.natural(inside, X ** (n + m), X ** (n + m)),
                        self(box.dom), self(box.cod))


class Rewriter(hypergraph.Rewriter):
    """
    A net rewritten in place, i.e. a :class:`~discopy.hypergraph.Rewriter`
    that finds its matches without a search: the active pairs are the
    spiders between two principal ports, kept on a stack, and each is
    rewritten by the double-pushout step of its rule, its active pair
    ``alpha >> beta[::-1]`` on the left and ``system(alpha, beta)`` on the
    right.

    Each agent of a hypergraph is upright, its principal port an output, or
    upside down, its dagger, its auxiliary ports in its own order however
    the net bends its wires. The rule of a pair is that of the two agents
    upright, the upright one first if there is one: two upright or two upside
    down meet on a cup or a cap, i.e. on a self-dual wire, and the rules of
    a system are assumed symmetric, as Lafont's are, so that either comes
    first. Two upright agents of dual types, e.g. ``A`` and ``A.r``, are
    the second one rotated, ``alpha >> beta.r``.

    Parameters:
        graph : The hypergraph of a net, see :meth:`Net.to_hypergraph`.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
    >>> rewriter = Rewriter((gamma >> delta[::-1]).to_hypergraph())
    >>> assert rewriter.interact(combinators) == 1
    >>> assert rewriter.to_hypergraph()\\
    ...     == combinators(gamma, delta).to_hypergraph()
    """
    def principal(self, j: int) -> int | None:
        """ The spider of the principal port of box ``j``, if an agent. """
        box = self.boxes[j]
        if not isinstance(box, Agent):
            return None
        return self.box_wires[j][0][0] if box.is_dagger\
            else self.box_wires[j][1][0]

    def active(self, spider: int) -> tuple[int, int] | None:
        """
        The two agents of an active pair on ``spider``, if any, the upright
        one first if there is one.
        """
        boxes = [j for j, *_ in self.incidence[spider]]
        if self.ports[spider] or len(boxes) != 2 or boxes[0] == boxes[1]\
                or any(self.principal(j) != spider for j in boxes):
            return None
        first, second = boxes
        return (second, first) if self.boxes[first].is_dagger\
            and not self.boxes[second].is_dagger else (first, second)

    @staticmethod
    def auxiliary(box: cat.Box, wires: tuple[tuple[int, ...], ...]
                  ) -> tuple[int, ...]:
        """ The spiders of the auxiliary ports of an agent, in its order. """
        return wires[1] if box.is_dagger else wires[0]

    def rule(self, system: System, j: int, k: int) -> hypergraph.Rule | None:
        """
        The rule of the active pair of agents ``j`` and ``k``, see
        :meth:`active`, or None if they do not interact.
        """
        alpha, beta = (
            cast(Agent, box[::-1] if box.is_dagger else box)
            for box in (self.boxes[j], self.boxes[k]))
        if beta.cod != alpha.cod:
            beta = cast(Agent, beta.r[::-1])
        right = system(alpha, beta)
        if right is None:
            return None
        return (alpha >> beta[::-1]).to_hypergraph(), right.to_hypergraph()

    def redex(self, system: System, spider: int
              ) -> tuple[tuple[int, int], hypergraph.Rule] | None:
        """
        The active pair on ``spider`` and its rule, or None if there is
        none or its agents do not interact.
        """
        if self.spider_types[spider] is None\
                or (pair := self.active(spider)) is None\
                or (rule := self.rule(system, *pair)) is None:
            return None
        return pair, rule

    def step(self, spider: int, pair: tuple[int, int],
             rule: hypergraph.Rule) -> list[int]:
        """
        Rewrite the active ``pair`` on ``spider`` with its ``rule``, see
        :meth:`redex`, returning the spiders where it may have made a new
        active pair: those of its auxiliary ports and the principal ports
        of its new agents.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
        >>> rewriter = Rewriter((gamma >> delta[::-1]).to_hypergraph())
        >>> spider = rewriter.principal(0)
        >>> _ = rewriter.step(spider, *rewriter.redex(combinators, spider))
        >>> assert rewriter.redex(combinators, spider) is None
        >>> assert rewriter.to_hypergraph()\\
        ...     == combinators(gamma, delta).to_hypergraph()
        """
        left, right = rule
        spiders = [0] * left.n_spiders
        spiders[left.box_wires[0][1][0]] = spider
        for i, j in enumerate(pair):
            for pattern, image in zip(
                    self.auxiliary(left.boxes[i], left.box_wires[i]),
                    self.auxiliary(self.boxes[j], self.box_wires[j])):
                spiders[pattern] = image
        new = self.substitute(left, right, (tuple(spiders), pair))
        return [self.find(image) for image in spiders] + [
            spider for j in new if (spider := self.principal(j)) is not None]

    def interact(self, system: System, max_steps: int | None = None) -> int:
        """
        Rewrite the active pairs with a :data:`System` until none is left,
        returning the number of steps.

        Parameters:
            system : The rules of the active pairs.
            max_steps : How many steps to take at most, unbounded if None.

        Raises:
            RuntimeError : If ``max_steps`` steps leave an active pair.
        """
        todo, steps = list(range(len(self.spider_types))), 0
        while todo:
            spider = self.find(todo.pop())
            if (redex := self.redex(system, spider)) is None:
                continue
            if steps == max_steps:
                raise RuntimeError(f"Exceeded {max_steps} reduction steps.")
            todo += self.step(spider, *redex)
            steps += 1
        return steps


class Name:
    """
    A name of the interaction calculus :cite:p:`FernandezMackie99`: one end of
    a wire of a net, the other end being the other occurrence of the name.

    The type of an end is that of the wire leaving the term it stands for,
    so that the two ends of a name have dual types, ``A`` and ``A.r``.

    Parameters:
        name : The name, shared by both ends of the wire.
        cod : The type of this end, one wire.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> x = Name("x", A)
    >>> print(x)
    x
    >>> assert x.names == [x] and x.substitute("x", Name("y", A)).name == "y"
    """
    def __init__(self, name: str, cod: compact.Ty):
        if len(cod) != 1:
            raise ValueError(messages.NOT_ATOMIC.format(cod, len(cod)))
        self.name, self.cod = name, cod

    def __eq__(self, other):
        return isinstance(other, Name)\
            and (self.name, self.cod) == (other.name, other.cod)

    def __hash__(self):
        return hash((self.name, self.cod))

    def __repr__(self):
        return f"{factory_name(type(self))}({self.name!r}, {self.cod!r})"

    def __str__(self):
        return self.name

    @property
    def names(self) -> list[Name]:
        """ The names in a term, from left to right: the name itself. """
        return [self]

    def substitute(self, name: str, term: Name | Term) -> Name | Term:
        """ The term in place of a name, ``t[term/name]`` in the calculus. """
        return term if self.name == name else self

    def rename(self, names: dict[str, str]) -> Name:
        """ The name renamed by a mapping, itself if the mapping misses it. """
        return type(self)(names.get(self.name, self.name), self.cod)


class Term:
    """
    A term of the interaction calculus :cite:p:`FernandezMackie99`: an agent
    applied to a term or a name on each of its auxiliary ports, i.e. a tree
    of agents with its principal port as root and names as leaves.

    The agent is either upright, of type its principal port ``A``, or upside
    down, i.e. the :meth:`~discopy.cat.Box.dagger` of an agent, of type
    ``A.r``: the type of a term is that of the wire leaving its root, and
    that of each argument the type of the wire leaving it.

    Parameters:
        agent : The agent at the root, upright or upside down.
        args : A name or a term for each of its auxiliary ports.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
    >>> term = Term(gamma, Name("x", A), Term(epsilon))
    >>> print(term)
    γ(x, ε)
    >>> assert term.cod == A and term.names == [Name("x", A)]
    >>> assert Term(gamma.dagger(), Name("x", A.r), Name("y", A.r)).cod == A.r
    >>> Term(gamma, Name("x", A))
    Traceback (most recent call last):
     ...
    ValueError: γ of auxiliary ports [A, A] does not apply to (x).
    """
    def __init__(self, agent: Agent, *args: Name | Term):
        assert_isinstance(agent, Agent)
        if agent.z:
            raise ValueError(messages.TYPE_ERROR.format(
                "an agent upright or upside down", agent))
        self.cod, ports = self.ports(agent)
        if [arg.cod for arg in args] != ports:
            raise ValueError(
                f"{agent} of auxiliary ports [{', '.join(map(str, ports))}] "
                f"does not apply to ({', '.join(map(str, args))}).")
        self.agent, self.args = agent, args

    @staticmethod
    def ports(agent) -> tuple[compact.Ty, list[compact.Ty]]:
        """
        The type of a term with an agent at its root, and that of each of its
        arguments: for an agent upside down, the duals of its ports.
        """
        if agent.is_dagger:
            return agent.dom.r, [
                agent.cod[i:i + 1].r for i in range(len(agent.cod))]
        return agent.cod, [agent.dom[i:i + 1] for i in range(len(agent.dom))]

    def __eq__(self, other):
        return isinstance(other, Term)\
            and (self.agent, self.args) == (other.agent, other.args)

    def __hash__(self):
        return hash((self.agent, self.args))

    def __repr__(self):
        return f"{factory_name(type(self))}("\
            + ", ".join(map(repr, (self.agent, ) + self.args)) + ")"

    def __str__(self):
        return str(self.agent) + (
            f"({', '.join(map(str, self.args))})" if self.args else "")

    @property
    def names(self) -> list[Name]:
        """ The names in a term, from left to right. """
        return [name for arg in self.args for name in arg.names]

    def substitute(self, name: str, term: Name | Term) -> Term:
        """ The term in place of a name, ``t[term/name]`` in the calculus. """
        return type(self)(self.agent, *(
            arg.substitute(name, term) for arg in self.args))

    def rename(self, names: dict[str, str]) -> Term:
        """ The term with its names renamed by a mapping. """
        return type(self)(
            self.agent, *(arg.rename(names) for arg in self.args))


class Configuration:
    """
    A configuration of the interaction calculus :cite:p:`FernandezMackie99`,
    ``⟨t1, ..., tn | v1 = w1, ..., vk = wk⟩``: an interface of terms and a
    multiset of equations between terms, each name occurring twice, i.e. a
    net cut into trees, see :meth:`to_net` and :meth:`from_net`.

    The trees of the interface are the outputs of the net, and those of its
    inputs, written ``⟨u1, ..., um → t1, ..., tn | ...⟩``, are the inputs, a
    term ``u`` of type ``X.r`` on an input of type ``X``. An equation joins
    two terms of dual types, as a cup does, and so do the two occurrences of
    a name, so that an active pair ``α >> β.dagger()`` is the equation
    ``α(...) = β[::-1](...)``.

    Parameters:
        interface : The terms on the outputs of the net.
        equations : The pairs of terms joined by a wire.
        inputs : The terms on the inputs of the net.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
    >>> x, y = Name("x", A), Name("y", A)
    >>> config = Configuration((y, ), ((
    ...     Term(gamma, x, Term(epsilon)),
    ...     Term(gamma.dagger(), Name("x", A.r), Name("y", A.r))), ))
    >>> print(config)
    ⟨y | γ(x, ε) = γ[::-1](x, y)⟩
    >>> print(Configuration.from_net(config.to_net()))
    ⟨x0 | γ(x1, ε) = γ[::-1](x1, x0)⟩
    >>> Configuration((x, x))
    Traceback (most recent call last):
     ...
    ValueError: Expected each name twice with dual types, got x: A, A instead.
    """
    def __init__(self, interface: Sequence[Name | Term] = (),
                 equations: Sequence[tuple[Name | Term, Name | Term]] = (),
                 inputs: Sequence[Name | Term] = ()):
        self.interface, self.inputs = tuple(interface), tuple(inputs)
        self.equations = tuple(map(tuple, equations))
        for left, right in self.equations:
            if left.cod != right.cod.r:
                raise ValueError(messages.TYPE_ERROR.format(
                    f"{right} of type {left.cod.r}", right.cod))
        ends = {}
        for name in self.names:
            ends.setdefault(name.name, []).append(name.cod)
        for name, cods in ends.items():
            if len(cods) != 2 or cods[0] != cods[1].r:
                raise ValueError(messages.TYPE_ERROR.format(
                    "each name twice with dual types",
                    f"{name}: {', '.join(map(str, cods))}"))

    @property
    def terms(self) -> list[Name | Term]:
        """ The inputs, the interface then each side of each equation. """
        return list(self.inputs + self.interface) + [
            side for equation in self.equations for side in equation]

    @property
    def names(self) -> list[Name]:
        """ The names of a configuration, each occurring twice. """
        return [name for term in self.terms for name in term.names]

    def __eq__(self, other):
        return isinstance(other, Configuration) and (
            self.interface, self.equations, self.inputs) == (
                other.interface, other.equations, other.inputs)

    def __hash__(self):
        return hash((self.interface, self.equations, self.inputs))

    def __repr__(self):
        inputs = f", inputs={self.inputs!r}" if self.inputs else ""
        return f"{factory_name(type(self))}({self.interface!r}, "\
            f"{self.equations!r}{inputs})"

    def __str__(self):
        inputs = ", ".join(map(str, self.inputs)) + " → " if self.inputs\
            else ""
        interface = ", ".join(map(str, self.interface))
        equations = ", ".join(
            f"{left} = {right}" for left, right in self.equations)
        return f"⟨{inputs}{interface} | {equations}⟩"

    def to_net(self) -> Net:
        """
        The net of a configuration: an agent for each node of its trees, and
        a wire for each name, each equation and each edge of its trees.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma = Agent("γ", A @ A, A)
        >>> x, y = Name("x", A), Name("y", A)
        >>> config = Configuration(
        ...     (Term(gamma, x, y), ), inputs=(Name("x", A.r), Name("y", A.r)))
        >>> print(config)
        ⟨x, y → γ(x, y) | ⟩
        >>> assert config.to_net() == gamma
        """
        parent, types, boxes, box_wires = [], [], [], []
        ends = {}

        def fresh(typ):
            parent.append(len(parent))
            types.append(typ)
            return len(parent) - 1

        def find(spider):
            while parent[spider] != spider:
                spider = parent[spider]
            return spider

        def place(term, spider):
            if isinstance(term, Name):
                ends.setdefault(term.name, []).append(spider)
                return
            args = [fresh(arg.cod) for arg in term.args]
            boxes.append(term.agent)
            box_wires.append(
                ((spider, ), tuple(args)) if term.agent.is_dagger
                else (tuple(args), (spider, )))
            for arg, wire in zip(term.args, args):
                place(arg, wire)

        dom_wires = tuple(fresh(term.cod) for term in self.inputs)
        cod_wires = tuple(fresh(term.cod) for term in self.interface)
        for term, spider in zip(
                self.inputs + self.interface, dom_wires + cod_wires):
            place(term, spider)
        for left, right in self.equations:
            spider = fresh(left.cod)
            place(left, spider)
            place(right, spider)
        for first, second in ends.values():
            parent[find(second)] = find(first)
        relabel = lambda wires: tuple(map(find, wires))
        wires = (relabel(dom_wires), tuple(
            (relabel(x), relabel(y)) for x, y in box_wires),
            relabel(cod_wires))
        dom = compact.Ty().tensor(*(term.cod.r for term in self.inputs))
        cod = compact.Ty().tensor(*(term.cod for term in self.interface))
        return hypergraph.Hypergraph[Net](
            dom, cod, tuple(boxes), wires,
            {find(s): types[s] for s in range(len(parent))}
        ).to_diagram()  # ty: ignore[invalid-return-type]

    @classmethod
    def from_net(cls, net: Net) -> Configuration:
        """
        The configuration of a net: a tree hangs from each agent whose
        principal port is on the boundary or on that of another agent, and
        a cycle of agents each on an auxiliary port of the next is cut by an
        equation ``x = t``. The names are ``x0``, ``x1``, ... in order.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
        >>> print(Configuration.from_net(epsilon @ A >> gamma))
        ⟨x0 → γ(ε, x0) | ⟩
        >>> print(Configuration.from_net(gamma >> gamma.dagger()))
        ⟨x0, x1 → x2, x3 | γ(x0, x1) = γ[::-1](x2, x3)⟩
        >>> print(Configuration.from_net(
        ...     Net.caps(A.r, A) >> A.r @ gamma.dagger()
        ...     >> Net.cups(A.r, A) @ A))
        ⟨x0 | x1 = γ[::-1](x1, x0)⟩
        """
        graph = net.to_hypergraph()
        n_inputs = len(graph.dom)
        ends, slots, box_ports, start = {}, {}, [], n_inputs
        for i, spider in enumerate(graph.flat_wires):
            ends.setdefault(spider, []).append(i)
        for i in range(n_inputs):
            slots[i] = graph.dom[i:i + 1].r
        for i in range(len(graph.cod)):
            slots[len(graph.flat_wires) - len(graph.cod) + i]\
                = graph.cod[i:i + 1]
        for box in graph.boxes:
            dom = list(range(start, start + len(box.dom)))
            start += len(box.dom)
            cod = list(range(start, start + len(box.cod)))
            start += len(box.cod)
            principal, aux = (dom[0], cod) if box.is_dagger else (cod[0], dom)
            box_ports.append((principal, aux))
            slots.update(zip(aux, Term.ports(box)[1]))
        other = {i: j for wire in ends.values() if len(wire) == 2
                 for i, j in (wire, wire[::-1])}
        owner = {principal: k for k, (principal, _) in enumerate(box_ports)}
        holder = {port: k for k, (_, aux) in enumerate(box_ports)
                  for port in aux}
        parent = lambda k: holder.get(other[box_ports[k][0]])

        cuts: list[int] = []
        for k in range(len(graph.boxes)):
            path: list[int | None] = []
            while k not in path + cuts + [None]:
                path, k = path + [k], parent(k)
            if k is not None and k in path:
                cuts.append(k)
        names = {}

        def name(port):
            spider = graph.flat_wires[port]
            names.setdefault(spider, f"x{len(names)}")
            return Name(names[spider], slots[port])

        def tree(k):
            return Term(graph.boxes[k], *map(arg, box_ports[k][1]))

        def arg(port):
            k = owner.get(other[port])
            return name(port) if k is None or k in cuts else tree(k)

        inputs = tuple(map(arg, range(n_inputs)))
        interface = tuple(map(arg, range(
            len(graph.flat_wires) - len(graph.cod), len(graph.flat_wires))))
        equations = [
            (tree(k), tree(owner[other[principal]]))
            for k, (principal, _) in enumerate(box_ports)
            if other[principal] in owner and owner[other[principal]] > k]
        for k in cuts:
            end = name(other[box_ports[k][0]])
            equations.append((Name(end.name, end.cod.r), tree(k)))
        for spider in graph.scalar_spiders:
            names.setdefault(spider, f"x{len(names)}")
            typ = graph.spider_types[spider]
            equations.append(
                (Name(names[spider], typ), Name(names[spider], typ.r)))
        return cls(interface, equations, inputs)

    def indirect(self, i: int) -> Configuration | None:
        """
        Substitute the term of the ``i``-th equation for its name, ``x = t``,
        at the other occurrence of the name, or ``None`` when neither side is
        a name, or when the name occurs in the term, a deadlock. This is one
        rule of the lightweight calculus, named after where the name occurs:
        communication in the side of an equation, ``t = x`` becoming
        ``t = t``, substitution inside one and collect in the interface.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
        >>> config = Configuration((Name("x", A), ), (
        ...     (Name("x", A.r), Term(gamma, Name("y", A), Term(epsilon))),
        ...     (Name("y", A.r), Term(epsilon))))
        >>> print(config.indirect(0))
        ⟨γ(y, ε) | y = ε⟩
        >>> print(config.indirect(1))
        ⟨x | x = γ(ε, ε)⟩
        >>> assert config.indirect(0).to_net() == config.to_net()
        """
        left, right = self.equations[i]
        name, term = (left, right) if isinstance(left, Name)\
            and left.name not in [x.name for x in right.names] else (
                right, left)
        if not isinstance(name, Name)\
                or name.name in [x.name for x in term.names]:
            return None
        rest = self.equations[:i] + self.equations[i + 1:]
        sub = lambda t: t.substitute(name.name, term)
        return type(self)(
            tuple(map(sub, self.interface)),
            tuple((sub(x), sub(y)) for x, y in rest),
            tuple(map(sub, self.inputs)))

    def interact(self, i: int, system: System) -> Configuration | None:
        """
        Rewrite the ``i``-th equation, ``α(t1, ..., tm) = β[::-1](s1, ...)``
        with ``α`` and ``β`` of the same principal port, by the net that a
        :data:`System` gives them, or ``None`` when it gives none: the
        equations of that net, with fresh names, are added with
        ``ti = ui`` for each of its inputs ``ui`` and ``vj = sj`` for each of
        its outputs ``vj``, as the interaction rule of the calculus does.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
        >>> x, y = Name("x", A), Name("y", A)
        >>> config = Configuration((Name("x", A.r), Name("y", A.r)), ((
        ...     Term(epsilon.dagger()), Term(gamma, x, y)), ))
        >>> print(config)
        ⟨x, y | ε[::-1] = γ(x, y)⟩
        >>> print(config.interact(0, combinators))
        ⟨x, y | x = ε[::-1], y = ε[::-1]⟩
        """
        term, other = self.equations[i]
        if isinstance(term, Term) and term.agent.is_dagger:
            term, other = other, term
        if not isinstance(term, Term) or not isinstance(other, Term)\
                or term.agent.is_dagger or not other.agent.is_dagger\
                or term.cod != other.cod.r:
            return None
        rule = system(term.agent, other.agent.dagger())
        if rule is None:
            return None
        result = type(self).from_net(rule)
        used = {x.name for x in self.names}
        fresh = {}
        for x in result.names:
            if x.name not in fresh:
                new = x.name
                while new in used:
                    new += "'"
                fresh[x.name] = new
                used.add(new)
        rename = lambda t: t.rename(fresh)
        equations = list(zip(term.args, map(rename, result.inputs)))\
            + list(zip(map(rename, result.interface), other.args))\
            + [(rename(x), rename(y)) for x, y in result.equations]
        return type(self)(
            self.interface,
            self.equations[:i] + tuple(equations) + self.equations[i + 1:],
            self.inputs)

    def normal_form(self, system: System) -> Configuration:
        """
        Reduce a configuration until no rule applies, every :meth:`indirect`
        before every :meth:`interact`. It need not terminate.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
        >>> epsilon = Agent("ε", compact.Ty(), A)
        >>> net = epsilon @ epsilon >> gamma >> delta.dagger()
        >>> config = Configuration.from_net(net)
        >>> print(config)
        ⟨x0, x1 | γ(ε, ε) = δ[::-1](x0, x1)⟩
        >>> print(config.normal_form(combinators))
        ⟨γ(ε, ε), γ(ε, ε) | ⟩
        """
        config = self
        while True:
            for step in (config.indirect, lambda i: config.interact(
                    i, system)):
                result = next(filter(None, map(
                    step, range(len(config.equations)))), None)
                if result is not None:
                    config = result
                    break
            else:
                return config


Rewrite = rewrite.Rewrite[Net]


class Interaction[category](rewrite.Step):
    """
    The interaction of an active pair by an interaction :data:`System`, a
    step of the rewrites of the ``category``, that of ``alpha`` when not
    given: from the active pair ``alpha >> beta.dagger()`` to the net the
    system sends it to.

    Parameters:
        alpha : The agent above, with its principal port as output.
        beta : The agent whose dagger is below, with its principal port as
            output.
        system : The system that rewrites the pair.
        is_dagger : Whether the step goes from the net back to the pair.

    Example
    -------
    >>> A = compact.Ty("A")
    >>> gamma, epsilon = Agent("γ", A @ A, A), Agent("ε", compact.Ty(), A)
    >>> step = Interaction(gamma, epsilon, combinators)
    >>> assert type(step).ar is Rewrite
    >>> print(step.dom, "|", step.cod)
    γ >> ε[::-1] | ε[::-1] @ A >> ε[::-1]
    >>> assert step.dagger().cod == step.dom
    >>> Interaction(gamma, Agent("f", A, A), combinators)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Agents γ and f do not interact.
    """
    serialised_attrs = ("alpha", "beta", "system", "*", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which an interaction is one.

        >>> from discopy import rewrite
        >>> assert Interaction.levels(Net) == (rewrite.Step[Net], )
        >>> assert issubclass(Interaction[Net], rewrite.Step[Net])
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the agent ``alpha``, the first argument. """
        return (args[0] if args else kwargs["alpha"]).ar

    def __init__(self, alpha: Agent, beta: Agent, system: System,
                 is_dagger=False):
        self.alpha, self.beta, self.system = alpha, beta, system
        dom, cod = alpha >> beta.dagger(), system(alpha, beta)
        if cod is None:
            raise AxiomError(messages.NO_INTERACTION.format(alpha, beta))
        dom, cod = (cod, dom) if is_dagger else (dom, cod)
        rewrite.Step.__init__(self, f"Interaction({alpha}, {beta})",
                              dom, cod, is_dagger=is_dagger)

    def __repr__(self):
        return f"interaction.Interaction({self.alpha!r}, {self.beta!r}, "\
            f"{self.system.__name__ if isinstance(self.system, FunctionType)
               else repr(self.system)}"\
            + (", is_dagger=True)" if self.is_dagger else ")")

    def dagger(self) -> Interaction:
        return type(self)(self.alpha, self.beta, self.system,
                          is_dagger=not self.is_dagger)

    def frame(self, t: float):
        """
        The drawing of the active pair until half way, then of the net it
        rewrites into: they need not have the same boxes.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        return (self.dom if t < .5 else self.cod).to_drawing()

    @classmethod
    def at(cls, net: Net, i: int, system: System) -> rewrite.Rewrite:
        """
        The rewrite of a net with one box in each layer that brings agent
        ``i`` and the agent at its principal port together, by interchangers
        and slides through permutations, see
        :class:`~discopy.monoidal.Interchange` and
        :class:`~discopy.symmetric.Slide`, then makes them interact.

        Parameters:
            net : The net to rewrite.
            i : The index of an agent with its principal port as output.
            system : The system that rewrites the pair.

        Raises:
            ValueError : When ``system`` raises on the pair, or sends it to
                a net of other boundaries.
            AxiomError : When a layer has more than one box, or the
                principal port of agent ``i`` meets no
                principal port through permutations, or ``system`` does not
                rewrite the pair.

        Example
        -------
        >>> A = compact.Ty("A")
        >>> gamma, delta = Agent("γ", A @ A, A), Agent("δ", A @ A, A)
        >>> epsilon = Agent("ε", compact.Ty(), A)
        >>> net = epsilon @ gamma >> Net.swap(A, A) >> A @ delta[::-1]
        >>> for layer in Interaction.at(net, 0, combinators).inside:
        ...     print(layer)
        Interchange(ε, γ, left=True) >> Swap(A, A) >> A @ δ[::-1]
        γ >> Slide(ε, Swap(A, A), 0) >> A @ δ[::-1]
        γ >> A @ Interaction(ε, δ)
        """
        if any(len(layer.boxes) != 1 for layer in net.inside):
            raise AxiomError(messages.NOT_ONE_BOX_EACH.format(net))
        if not isinstance(net.boxes[i], Agent) or net.boxes[i].is_upside_down:
            raise AxiomError(messages.NOT_AN_ACTIVE_PAIR.format(
                net.boxes[i], i))
        result = net.Rewrite.id(net)
        while i + 1 < len(result.cod):
            diagram = result.cod
            alpha, below = diagram.boxes[i:i + 2]
            port, offset = diagram.offsets[i:i + 2]
            if not offset <= port < offset + len(below.dom):
                result >>= monoidal.Interchange.at(diagram, i)
                i += 1
            elif isinstance(below, symmetric.Permutation):
                result >>= symmetric.Slide.at(diagram, i)
                i += len(result.cod) - len(diagram) + 1
            elif isinstance(below, Agent) and below.is_upside_down\
                    and port == offset:
                pair = alpha >> below
                try:
                    rule = system(alpha, below.dagger())
                except AxiomError as error:
                    raise ValueError(messages.RULE_RAISED.format(
                        alpha, below.dagger(), error)) from error
                if rule is None:
                    break
                if (rule.dom, rule.cod) != (pair.dom, pair.cod):
                    raise ValueError(messages.NOT_PARALLEL.format(*(
                        f"{d}: {d.dom} -> {d.cod}" for d in (pair, rule))))
                step = cls(alpha, below.dagger(), system)
                wires = diagram.inside[i].dom
                return result >> step.whisker(
                    diagram[:i], diagram[i + 2:], wires[:port],
                    wires[port + len(alpha.dom):])
            else:
                break
        raise AxiomError(messages.NOT_AN_ACTIVE_PAIR.format(net.boxes[i], i))
