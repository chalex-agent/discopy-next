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
    Diagram
    Net
    Box
    Agent
    Rewriter

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        Int
        combinators

Example
-------

>>> from discopy.lambek import pregroup
>>> from discopy.lambek.pregroup import Word, Cup, Diagram, Functor
>>> s, n = map(pregroup.Ty, "sn")
>>> Alice, loves, Bob\\
...     = Word('Alice', n), Word('loves', n.r @ s @ n.l), Word('Bob', n)
>>> who = Word('who', n.r @ n @ (n.r @ s).l)
>>> noun_phrase = Alice @ who @ loves @ Bob\\
...     >> Cup(n, n.r) @ n @ Diagram.cups((n.r @ s).l, n.r @ s) @ Cup(n.l, n)

>>> from discopy.frobenius import Ty as T, Diagram as D, Box, Swap
>>> S, N = map(T, "SN")
>>> F = Functor(
...     ob_map={s: Ty[T](S), n: Ty[T](N)},
...     ar_map={Alice: Box('A', T(), N),
...         who: Box('W', S @ N, N @ N),
...         loves: Box('L', N @ N, S),
...         Bob: Box('B', T(), N)},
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
from typing import Callable, Self, Sequence, cast
from dataclasses import dataclass
from functools import wraps
from itertools import combinations
from operator import index

from discopy import (
    balanced,
    cat,
    compact,
    frobenius,
    hypergraph,
    pivotal,
    ribbon,
    messages
)
from discopy.abc import (
    CompactCategory, DaggerCategory, DaggerMonoidalCategory, Nat, Pregroup,
    RibbonCategory, RigidCategory, SymmetricCategory, TracedCategory)
from discopy.feedback import symmetric as feedback_symmetric
from discopy.testable import Equation, TestableGeneric, axiom, quotient
from discopy.cat import assert_iscomposable
from discopy.python import finset
from discopy.utils import (
    AxiomError, BinaryBoxConstructor, factory, classproperty, unbiased,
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

    >>> from discopy.pivotal import Ty as T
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
        >>> for x in (Ty[T](T('x'), T('y')), Ty[int](1, 2)):
        ...     assert loads(dumps(x)) == x
        """
        positive, negative = (
            half.to_tree() if hasattr(half, 'to_tree') else half
            for half in (self.positive, self.negative))
        return {
            'factory': factory_name(get_origin(type(self))),
            'natural': factory_name(self.natural),
            'positive': positive, 'negative': negative}

    @classmethod
    def from_tree(cls, tree: dict) -> Ty:
        """ Decode a serialised integer type, see :meth:`to_tree`. """
        factory = cls[resolve_factory(tree['natural'])]
        return factory(*(
            from_tree(half) if isinstance(half, dict) else half
            for half in (tree['positive'], tree['negative'])))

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
        >>> x = Ty[T](T('x'), T('y'))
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

        >>> from discopy.pivotal import Ty as T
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


@factory
@dataclass(unsafe_hash=True)
class Diagram[natural](
        RibbonCategory, DaggerMonoidalCategory, TestableGeneric):
    """
    An integer diagram from ``x`` to ``y`` is a :attr:`natural` diagram
    from ``x.positive @ y.negative`` to ``y.positive @ x.negative``, i.e.
    the positive halves go forward and the negative halves backward.

    Parameters:
        inside : The natural diagram inside.
        dom : The domain of the diagram, i.e. its input.
        cod : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> from discopy.ribbon import Ty as T, Box
    >>> x, y = Ty[T]('x', 'u'), Ty[T]('y', 'v')
    >>> f = Diagram(Box('f', T('x', 'v'), T('y', 'u')), x, y)
    >>> assert f.inside.dom == x.positive @ y.negative
    >>> assert f.inside.cod == y.positive @ x.negative

    Note
    ----
    By default we take ``natural = ribbon.Diagram`` but this can be any class
    with the methods for a balanced traced category, or for a symmetric traced
    one, see :meth:`is_symmetric`. For example, the category of boolean
    matrices with the direct sum has a trace given by reflexive transitive
    closure. We can use it to check the snake equations:

    >>> from discopy.abc import Nat
    >>> from discopy.matrix import Matrix
    >>> T, D = Ty[Nat], Diagram[Matrix[bool]]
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
    >>> square = Diagram[Function](inside, R, R)
    >>> assert (square @ square).inside(2., 3., 1., 1.) == (4., 9., 6., 4.)
    >>> assert (square >> square).dom == R == (square >> square).cod
    """
    @classmethod
    def checked_params(cls) -> tuple:
        """
        The free traced symmetric and compact categories: the planar ones
        have no normal form to compare the insides of their integer
        diagrams by yet.
        """
        return (feedback_symmetric.Diagram, compact.Diagram)

    ar = classproperty(lambda cls: cls)
    natural = ribbon.Diagram

    ob = classproperty(lambda cls: Ty[cls.natural.ob])

    inside: natural
    dom: Ty
    cod: Ty

    @classmethod
    def equation_factory(cls, *terms: Diagram) -> Equation:
        """
        The equation of a law, compared by the boundaries of its terms and
        by the equation of the :attr:`natural` category on their insides.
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
        >>> x, y = Ty[T]('x', 'u'), Ty[T]('y', 'v')
        >>> f = Diagram(Box('f', T('x', 'v'), T('y', 'u')), x, y)
        >>> assert loads(dumps(f)) == f
        """
        return {
            'factory': factory_name(get_origin(type(self))),
            'natural': factory_name(self.natural),
            'inside': self.inside.to_tree(),
            'dom': self.dom.to_tree(),
            'cod': self.cod.to_tree()}

    @classmethod
    def from_tree(cls, tree: dict) -> Diagram:
        """ Decode a serialised integer diagram, see :meth:`to_tree`. """
        factory = cls[resolve_factory(tree['natural'])]
        return factory(*map(from_tree, (
            tree['inside'], tree['dom'], tree['cod'])))

    @classmethod
    def has_dagger(cls) -> bool:
        """
        Whether the integer diagrams have a dagger: when the :attr:`natural`
        category is a :class:`~discopy.abc.DaggerCategory`, so that a functor
        into integer diagrams over e.g. :class:`~discopy.python.Function`
        reads a daggered box off its :code:`ar_map`.

        >>> from discopy import compact, python
        >>> assert Diagram[compact.Diagram].has_dagger()
        >>> assert not Diagram[python.Function].has_dagger()
        """
        return issubclass(cls.natural, DaggerCategory)

    @classmethod
    def subscript_bases(cls, natural) -> tuple[type, ...]:
        """
        Compact rather than ribbon when the :attr:`natural` category is
        symmetric, so that integer diagrams declare as much structure as
        they have, see :meth:`is_symmetric`.

        >>> from discopy import compact
        >>> assert issubclass(Diagram[compact.Diagram], CompactCategory)
        >>> assert not issubclass(Diagram, CompactCategory)
        """
        return (CompactCategory, )\
            if issubclass(natural, SymmetricCategory) else ()

    @classmethod
    def swap(cls, left: Ty, right: Ty) -> Diagram:
        """
        The swap of integer diagrams, their braid when the :attr:`natural`
        category is symmetric.

        >>> from discopy.compact import Ty as T, Diagram as D
        >>> x, y = Ty[T]('x', 'u'), Ty[T]('y', 'v')
        >>> assert Diagram[D].swap(x, y) == Diagram[D].braid(x, y)
        """
        if not cls.is_symmetric():
            raise AxiomError(messages.NO_SWAP.format(
                factory_name(cls.natural)))
        return cls.braid(left, right)

    @classmethod
    def is_symmetric(cls) -> bool:
        """
        Whether the integer diagrams are symmetric, i.e. compact rather than
        ribbon: when the :attr:`natural` category is, in which case its braid
        is its own inverse and its twist is the identity, so that it need not
        have a dagger nor a twist.
        """
        return issubclass(cls.natural, SymmetricCategory)

    @classmethod
    def natural_braid(
            cls, left: natural.ob, right: natural.ob, inverse: bool = False
            ) -> natural:
        """
        The braid of the :attr:`natural` category or its inverse, i.e. the
        dagger of the braid, or the braid the other way around when
        :meth:`is_symmetric`.

        Parameters:
            left : The natural type on the left of the braid.
            right : The natural type on the right of the braid.
            inverse : Whether to take the inverse, from ``right @ left``.
        """
        if not inverse:
            return cls.natural.braid(
                left, right)  # ty: ignore[invalid-return-type]
        if cls.is_symmetric():
            return cls.natural.braid(
                right, left)  # ty: ignore[invalid-return-type]
        return cls.natural.braid(left, right).dagger()

    @classmethod
    def natural_twist(cls, dom: natural.ob, inverse: bool = False) -> natural:
        """
        The twist of the :attr:`natural` category or its inverse, i.e. the
        dagger of the twist, or the identity when :meth:`is_symmetric`.

        Parameters:
            dom : The natural type to twist.
            inverse : Whether to take the inverse twist.
        """
        if cls.is_symmetric():
            return cls.natural.id(dom)
        twist = cls.natural.twist(dom)
        if inverse:
            twist = twist.dagger()
        return twist  # ty: ignore[invalid-return-type]

    @unbiased
    def then(self, other: Diagram):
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
        >>> f = Diagram[D](B('f', x0 @ y1, y0 @ x1), X, Y)
        >>> g = Diagram[D](B('g', y0 @ z1, z0 @ y1), Y, Z)
        >>> (f >> g).draw(doctest='docs/_static/int/composition.svg')

        .. image:: /_static/int/composition.svg
            :align: center

        Note
        ----

        In the compact case, composition is equivalent to symmetric feedback:

        >>> from discopy.interaction import *
        >>> from discopy.compact import Ty, Box, Swap, Cup, Cap
        >>> x0, y0, z0 = map(Ty, ["x0", "y0", "z0"])
        >>> x1, y1, z1 = map(Ty, ["x1", "y1", "z1"])
        >>> f_, g_ = Box('f', x0 @ y1, x1 @ y0), Box('g', y0 @ z1, y1 @ z0)
        >>> caps = (x0 @ Cap(y1, y1.r) @ Cap(y0.r, y0) @ z1).foliation()
        >>> cups = (x1 @ Cup(y0, y0.r) @ Cup(y1.r, y1) @ z0).foliation()
        >>> symmetric_feedback =\\
        ...     caps >> (f_ @ Swap(y1.r, y0.r) @ g_).foliation() >> cups
        >>> symmetric_feedback.draw(
        ...     doctest='docs/_static/int/symmetric-feedback.svg')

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
    def id(cls, dom: Ty | None = None) -> Diagram:
        """
        The identity on an integer type.

        Parameters:
            dom : The integer type on which to take the identity.

        Example
        -------

        >>> from discopy.ribbon import Ty as T, Diagram as D, Box as B
        >>> x, y, u, v = map(Ty[T], "xyuv")
        >>> f = Diagram[D](B('f', T('x', 'v'), T('y', 'u')), x @ -u, y @ -v)
        >>> (Diagram[D].id(x @ -u) >> f).draw(
        ...     doctest='docs/_static/int/idl.svg')

        .. image:: /_static/int/idl.svg
            :align: center

        >>> (f >> Diagram[D].id(y @ -v)).draw(
        ...     doctest='docs/_static/int/idr.svg')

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
        >>> x_, y_, u_, v_ = map(lambda x: Ty[T](x + '_'), "xyuv")
        >>> f = Diagram[D](B('f', T('x', 'v'), T('y', 'u')), x @ -u, y @ -v)
        >>> f_ = Diagram[D](
        ...     B('f_', T('x_', 'v_'), T('y_', 'u_')), x_ @ -u_, y_ @ -v_)
        >>> (f @ f_).draw(doctest='docs/_static/int/tensor.svg')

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
    def braid(cls, left: Ty, right: Ty) -> Diagram:
        """
        The braid of integer diagrams is given by the following diagram:

        >>> from discopy.ribbon import Ty as T, Diagram as D, Box as B
        >>> x, u, y, v = map(Ty[T], "xuyv")
        >>> Diagram.braid(x @ -u, y @ -v).draw(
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
    def permutation(cls, xs: Sequence[int], doms: Sequence[Ty]) -> Diagram:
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

    @classmethod
    def cups(cls, left: Ty, right: Ty) -> Diagram:
        """
        The integer cups are given by natural identities.

        Parameters:
            left : The left-hand side of the cups.
            right : The right-hand side of the cups.

        Example
        -------

        This is what the snake equations look like:

        >>> from discopy.monoidal import Equation
        >>> x = Ty('x')
        >>> Equation(
        ...     Diagram.caps(x, -x) @ x >> x @ Diagram.cups(-x, x),
        ...     Diagram.id(x),
        ...     x @ Diagram.caps(-x, x) >> Diagram.cups(x, -x) @ x).draw(
        ...         doctest="docs/_static/int/int-snake-equations.svg")

        .. image:: /_static/int/int-snake-equations.svg
            :align: center
        """
        left.assert_isadjoint(right)
        inside = cls.natural.id(left.positive @ left.negative)
        return cls(inside, left @ right, type(left)())

    @classmethod
    def caps(cls, left: Ty, right: Ty) -> Diagram:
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
        >>> f = Diagram[D](B('f', T('x', 'v'), T('y', 'u')), x @ -u, y @ -v)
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
        >>> x = Ty[frobenius.Ty]('x')
        >>> D = Diagram[frobenius.Diagram]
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
    def naturality(self, i: int, left=True, down=True, braid=None) -> Diagram:
        return type(self)(
            self.inside.naturality(i, left, down, braid), self.dom, self.cod)

    def trace(self, n: int | tuple[int, int] = 1, left: bool = False
              ) -> Diagram:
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
        >>> f = Diagram[D](
        ...     Box('f', a @ u @ u_ @ b_, b @ u @ u_ @ a_), A @ U, B @ U)
        >>> assert f.trace().dom == A and f.trace().cod == B
        >>> f.trace().draw(doctest="docs/_static/int/trace.svg")

        .. image:: /_static/int/trace.svg
            :align: center

        Note
        ----
        Integer diagrams are compact, so the trace is also the feedback loop
        made of cups and caps, up to the axioms of traced categories, which
        the hypergraph decides when the natural category is symmetric:

        >>> feedback = A @ Diagram[D].caps(U, -U) >> f @ -U\\
        ...     >> B @ Diagram[D].cups(U, -U)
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
        >>> box = Box('f', a @ u @ u_ @ a_, a @ u @ u_ @ a_)
        >>> f = Diagram[D](box, A @ U, A @ U)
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
    def twist(cls, dom: Ty) -> Diagram:
        """
        The twist of an integer type is the trace of its braid, as in
        :mod:`~discopy.ribbon`, i.e. the identity when :meth:`is_symmetric`.

        Parameters:
            dom : The integer type to twist.

        Example
        -------
        >>> from discopy import compact
        >>> x = Ty('x')
        >>> assert Diagram.twist(x).dom == x == Diagram.twist(x).cod
        >>> X = Ty[compact.Ty]('x')
        >>> assert Diagram[compact.Diagram].twist(X)\\
        ...     == Diagram[compact.Diagram].id(X)
        """
        if cls.is_symmetric():
            return cls.id(dom)
        return cls.braid(dom, dom).trace(
            tuple(map(len, dom)))  # ty: ignore[invalid-argument-type]

    def curry(self, n: int | tuple[int, int] = 1, left: bool = True
              ) -> Diagram:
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
        >>> f = Diagram[D](Box('f', x @ y_, y @ x_), X, Y)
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
                ) -> Diagram:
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

    def rotate(self, left: bool = False) -> Diagram:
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


def Int(category: type[TracedCategory]) -> type[RibbonCategory]:
    """
    The Int construction, i.e. the free ribbon category on a given balanced
    traced `category`, or the free compact category on a symmetric traced
    one, with :class:`interaction.Ty` as objects and
    :class:`interaction.Diagram` as arrows.

    Parameters:
        category : A balanced or symmetric traced category, i.e. an arrow
            type.

    Example
    -------
    >>> from discopy.ribbon import Diagram as D
    >>> assert Int(D) == Diagram[D]
    """
    return Diagram[category]  # ty: ignore[invalid-type-form]


Id = Diagram.id

for name in (
        "trace_dinaturality_left", "trace_dinaturality_right",
        "trace_iteration_left", "trace_iteration_right",
        "trace_naturality_left", "trace_naturality_right",
        "currying_eta_left", "currying_eta_right",
        "currying_naturality_left", "currying_naturality_right",
        "joining", "tightening", "sliding",
        "strength", "feedback_right", "trace_left",
        "trace_right", "curry_left", "curry_right", "trace_duals"):
    setattr(Diagram, name, getattr(RibbonCategory, name).inapplicable(
        messages.PAIR_LENGTH))

Diagram[compact.Diagram].dagger_involution_rigid\
    = DaggerMonoidalCategory.dagger_involution.weaken(within=RigidCategory)
Diagram[compact.Diagram].dagger_contravariance_rigid\
    = DaggerMonoidalCategory.dagger_contravariance.weaken(within=RigidCategory)
Diagram[compact.Diagram].dagger_monoidality_symmetric\
    = DaggerMonoidalCategory.dagger_monoidality.weaken(
        within=SymmetricCategory)


@factory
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
    >>> A = compact.Ty('A')
    >>> gamma, gamma_r = Agent('γ', A @ A, A), Agent('γ', A.r @ A.r, A.r)
    >>> pair = gamma @ gamma_r >> Net.cups(A, A.r)
    >>> assert isinstance(pair, Net) and pair.cod == compact.Ty()
    >>> assert pair.to_hypergraph().to_diagram().boxes[:2] == [
    ...     gamma, gamma_r]
    """
    trace_factory = classmethod(compact.Diagram.dual_trace.__func__)

    joining = compact.Diagram.joining.inapplicable(
        "A net has no delay: its feedback is its trace, a cap and a cup.")
    str_transparency = compact.Diagram.str_transparency.failing(
        "The string of a self-dual wire reads back as a typed one, see "
        "https://github.com/rel-int/discopy-next/issues/901.")

    @classmethod
    def environment(cls) -> dict:
        """
        The namespace of a compact diagram, with ``Id`` and ``Ty`` those of a
        net rather than those of :class:`Diagram`, which this module binds.

        >>> x = compact.Ty('x')
        >>> assert eval(str(Net.id(x)), Net.str_environment(Net.id(x)))\\
        ...     == Net.id(x)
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
        >>> x, y = compact.Ty('x'), compact.Ty('y')
        >>> net = find(Net.strategy(dom=x, cod=y.r), lambda net: True)
        >>> assert (net.dom, net.cod) == (x, y.r)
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
                [compact.Ty('x'), compact.Ty(frobenius.Wire('x'))]))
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
        >>> x = compact.Ty(frobenius.Wire('x'))
        >>> gamma, delta = Agent('γ', x @ x, x), Agent('δ', x @ x, x)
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


class Box(compact.Box, Net):
    """
    A box in an interaction net: an :class:`Agent`, or a cup, a cap or a
    swap wiring agents together.

    Example
    -------
    >>> A = compact.Ty('A')
    >>> gamma = Agent('γ', A @ A, A)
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
    >>> A = compact.Ty('A')
    >>> gamma, delta_0 = Agent('γ', A @ A, A), Agent('δ', A @ A, A, data=0)
    >>> assert (gamma >> delta_0.dagger()).boxes == [gamma, delta_0[::-1]]
    >>> assert delta_0[::-1][::-1] == delta_0 == delta_0.r.l
    >>> assert len(delta_0.r.dom) == 1 and len(delta_0.r[::-1].cod) == 1
    >>> Agent('f', A, A @ A)
    Traceback (most recent call last):
     ...
    ValueError: Agent has one principal port, got A @ A.
    """
    def __init__(self, name: str, dom: compact.Ty, cod: compact.Ty,
                 **params):
        upside_down = bool(params.get("is_dagger")) != bool(
            params.get("z", 0) % 2)
        port = dom if upside_down else cod
        if len(port) != 1:
            raise ValueError(
                f"{type(self).__name__} has one principal port, got {port}.")
        super().__init__(name, dom, cod, **params)


class Cup(compact.Cup, Box):
    """
    A cup in an interaction net, where two principal ports meet.

    Example
    -------
    >>> A = compact.Ty('A')
    >>> assert Net.cups(A, A.r).boxes == [Cup(A, A.r)]
    """


class Cap(compact.Cap, Box):
    """
    A cap in an interaction net.

    Example
    -------
    >>> A = compact.Ty('A')
    >>> assert Net.caps(A.r, A).boxes == [Cap(A.r, A)]
    """


class Permutation(compact.Permutation, Box):
    """
    A permutation in an interaction net.

    Example
    -------
    >>> A, B = compact.Ty('A'), compact.Ty('B')
    >>> assert Net.permutation([1, 0], A @ B).cod == B @ A
    """


class Swap(Permutation, compact.Swap, BinaryBoxConstructor, Box):
    """
    A swap in an interaction net.

    Example
    -------
    >>> A, B = compact.Ty('A'), compact.Ty('B')
    >>> assert Net.swap(A, B) == Swap(A, B)
    """


Net.box_factory = Agent

Net.cup_factory, Net.cap_factory = Cup, Cap
Net.swap_factory, Net.permutation_factory = Swap, Permutation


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
    >>> A = compact.Ty('A')
    >>> gamma, delta = Agent('γ', A @ A, A), Agent('δ', A @ A, A)
    >>> epsilon = Agent('ε', compact.Ty(), A)
    >>> assert combinators(gamma, gamma) == Net.id(A @ A)
    >>> assert combinators(gamma, delta).to_hypergraph() == (
    ...     delta[::-1] @ delta[::-1] >> A @ Net.swap(A, A) @ A
    ...     >> gamma @ gamma).to_hypergraph()
    >>> assert combinators(gamma, epsilon) == epsilon[::-1] @ epsilon[::-1]
    >>> assert combinators(gamma, Agent('f', A, A)) is None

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
    first.

    Parameters:
        graph : The hypergraph of a net, see :meth:`Net.to_hypergraph`.

    Example
    -------
    >>> A = compact.Ty('A')
    >>> gamma, delta = Agent('γ', A @ A, A), Agent('δ', A @ A, A)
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
        >>> A = compact.Ty('A')
        >>> gamma, delta = Agent('γ', A @ A, A), Agent('δ', A @ A, A)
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
