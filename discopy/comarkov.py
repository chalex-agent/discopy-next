# -*- coding: utf-8 -*-

"""
The free comarkov category, i.e. a symmetric category with a supply of
commutative monoids, the dual of :mod:`markov`.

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
    Swap
    Permutation
    Merge
    Noise
    Functor
    TermBase
    Variable
    Constant
    Application
    Kappa

Axioms
------

>>> x = Ty('x')

>>> merge, noise = Merge(x), Merge(x, n=0)

Commutative monoid
==================

>>> unitality = Equation(noise @ x >> merge, Id(x), x @ noise >> merge)
>>> associativity = Equation(merge @ x >> merge, x @ merge >> merge)
>>> commutativity = Equation(Swap(x, x) >> merge, merge)
>>> assert unitality and associativity and commutativity
>>> Equation(unitality, associativity, commutativity, symbol='').draw(
...     doctest="docs/_static/frobenius/monoid.svg")

.. image:: /_static/frobenius/monoid.svg
    :align: center

Coherence
=========

>>> assert Equation(Diagram.merge(x @ x, n=0), noise @ noise)
>>> assert Equation(Diagram.merge(x @ x),
...     x @ Swap(x, x) @ x >> merge @ merge)

Note
----
Equality of comarkov diagrams is computed by translation to hypergraph.
Merge boxes are translated to spiders, thus when they appear in the same
diagram as the copy boxes of :mod:`markov` they automatically satisfy the
:mod:`frobenius` axioms.
"""

from __future__ import annotations

from collections.abc import Sized
from operator import index
from typing import ClassVar

from discopy import symmetric, monoidal, cmap, hypergraph, messages, op
from discopy.abc import (
    ComarkovCategory, DaggerCategory, DaggerMonoidalCategory, MarkovCategory)
from discopy.cat import factory, kappa_calculus
from discopy.monoidal import (  # noqa: F401  pylint: disable=unused-import
    Wire)
from discopy.python import finset
from discopy.utils import (
    BinaryBoxConstructor, AxiomError, assert_isatomic, assert_iscomposable,
    factory_key, factory_name, from_tree)


@factory
class Ty(symmetric.Ty):
    """
    A comarkov type: applied to a function, a term of this module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(symmetric.Nat, Ty):
    """
    A natural number ``n`` seen as a comarkov type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


class Layer(symmetric.Layer):
    """
    A tensor product of generators and non-empty plumbing, where plumbing is
    a type when it is the identity and a :class:`Function` otherwise, i.e.
    merges, noise and permutations, the dual of :class:`~discopy.markov.Layer`.

    Parameters:
        inside : Generators and plumbing, with at least one generator or one
                 function other than the identity.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> f = Box('f', x, y)
    >>> assert Layer(Merge(x), y, f, Noise(y)).boxes_or_types == (
    ...     Function(x @ y, [0, 0, 1]), f, Noise(y))
    """


@factory
class Diagram(symmetric.Diagram, ComarkovCategory):
    """
    A comarkov diagram is a symmetric diagram with :class:`Merge` boxes.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (monoidal.Ty) : The domain of the diagram, i.e. its input.
        cod (monoidal.Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    merge_factory: ClassVar[type["Merge"]]
    noise_factory: ClassVar[type["Noise"]]
    function_factory: ClassVar[type["Function"]]
    layer_factory = Layer

    map_agreement = monoidal.Diagram.map_agreement.failing(
        messages.MAP_HAS_NO_SPIDERS)
    dagger_involution = DaggerCategory.dagger_involution.failing(
        messages.COMARKOV_HAS_NO_DAGGER)
    dagger_contravariance = DaggerCategory.dagger_contravariance.failing(
        messages.COMARKOV_HAS_NO_DAGGER)
    dagger_monoidality = DaggerMonoidalCategory.dagger_monoidality.failing(
        messages.COMARKOV_HAS_NO_DAGGER)

    @classmethod
    def spider_factory(cls, n_legs_in, n_legs_out, typ, phase=None):
        if phase is not None or n_legs_out != 1:
            raise ValueError(messages.NO_SUCH_SPIDER.format(
                factory_name(cls), "merges"))
        return cls.merge_factory(typ, n_legs_in)

    @classmethod
    def merge(cls, x: monoidal.Ty, n=2) -> Diagram:
        """
        Merge :code:`n` copies of a given type :code:`x` into one.

        Parameters:
            x : The type to merge.
            n : The number of copies.

        Note
        ----
        A category with native functions merges a type as one
        :class:`Function`.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert Diagram.merge(x @ y) == Function(x @ y, [0, 1, 0, 1])
        """
        if cls.function_factory.ar is cls:
            return cls.from_function(finset.Cofunction.copy(len(x), n), x)
        from discopy import frobenius
        return frobenius.Diagram.spiders.__func__(
            cls, n, 1, x)  # ty: ignore[invalid-argument-type]

    @classmethod
    def from_function(cls, func, cod: monoidal.Ty) -> Diagram:
        """
        A native :class:`Function` box when the category has a matching
        function factory, its decomposition by
        :meth:`~discopy.abc.ComarkovCategory.function` otherwise. A
        bijection becomes the permutation that undoes it, see
        :meth:`from_permutation`, the identity the identity diagram.

        Parameters:
            func : The output each input goes to, as a list.
            cod : The type to merge into.

        Example
        -------
        >>> x, y = Ty('x'), Ty('y')
        >>> assert Diagram.from_function([1, 0, 0], x @ y)\\
        ...     == Function(x @ y, [1, 0, 0])
        >>> assert Diagram.from_function([1, 0], x @ y) == Swap(y, x)
        """
        func = list(func)
        if sorted(func) == list(range(len(cod))):
            dom = cod[:0].tensor(*(cod[i] for i in func))
            return cls.from_permutation(  # ty: ignore[invalid-return-type]
                finset.Permutation(func).dagger(), dom)
        if cls.function_factory.ar is cls:
            return cls.function_factory(cod, func)
        return super().from_function(func, cod)


class Box(symmetric.Box, Diagram):
    """
    A comarkov box is a symmetric box in a comarkov diagram.

    Parameters:
        name (str) : The name of the box.
        dom (monoidal.Ty) : The domain of the box, i.e. its input.
        cod (monoidal.Ty) : The codomain of the box, i.e. its output.
    """


class Function(Box):
    """
    A function between finite sets as plumbing: input ``i`` goes to output
    ``func[i]``, i.e. ``dom[i] == cod[func[i]]``. In a comarkov category
    plumbing is a function: the list is a function from inputs to outputs,
    read forwards. An output that no input goes to is noise, one that
    several inputs go to is their merge, so that a function holds an arrow
    of :class:`op.Comarkov[finset.Cofunction] <discopy.op.Comarkov>`, the
    free comarkov category on one object, i.e. the category of finite sets
    and functions as the opposite of that of cofunctions.

    It is the formal reverse of :class:`~discopy.markov.Cofunction` with the
    same arguments, which is its dagger in a category that is both. A
    :class:`Layer` stores it as plumbing rather than as a generator. A
    bijection constructs a :class:`Permutation`, a function onto one wire
    a :class:`Merge` or a :class:`Noise`, see
    :meth:`Diagram.from_function`.

    Parameters:
        cod : The codomain, i.e. the wires to merge into.
        func : The output each input goes to, as a list.

    Examples
    --------
    >>> x, y = Ty('x'), Ty('y')
    >>> f = Function(x @ y, [1, 0, 0])
    >>> assert f.dom == y @ x @ x
    >>> assert Equation(f, y @ Merge(x) >> Swap(y, x))
    >>> assert Function(x, [0, 0]) == Merge(x)
    >>> assert Function(x, []) == Noise(x)
    >>> assert Function(x @ y, [1, 0]) == Swap(y, x)

    Tensoring functions gives one function:

    >>> assert Merge(x) @ Noise(y) == Function(x @ y, [0, 0])
    >>> f.draw(doctest='docs/_static/comarkov/function.svg')

    .. image:: /_static/comarkov/function.svg
        :align: center
    """
    def __new__(cls, cod: monoidal.Ty | None = None, func=None):
        if cod is None or cls is not cls.ar.function_factory:
            return super().__new__(cls)
        func = list(func)  # ty: ignore[invalid-argument-type]
        if sorted(func) == list(range(len(cod))):
            return cls.ar.from_function(func, cod)
        if len(cod) == 1 and not any(func):
            return cls.ar.merge_factory(cod, len(func))
        return super().__new__(cls)

    def __init__(self, cod: monoidal.Ty, func):
        cofunc = finset.Cofunction(
            list(func), finset.Nat(len(cod)), finset.Nat(len(func)))
        self.func = op.Comarkov(cofunc)  # ty: ignore[invalid-argument-type]
        dom = cod[:0].tensor(*(cod[i] for i in cofunc))
        Box.__init__(self, f"Function({list(cofunc)})", dom, cod)

    def __getnewargs__(self):
        """
        The arguments of :meth:`__new__`, which a pickle reads.

        >>> x, y = map(Ty, "xy")
        >>> f = Function(x @ y, [1, 0, 0])
        >>> assert Function(*f.__getnewargs__()) == f
        """
        return self.cod, list(self.func.inside)

    @property
    def is_identity(self) -> bool:
        """ Whether the underlying function is the identity. """
        return list(self.func.inside) == list(range(len(self.cod)))

    @property
    def size(self) -> int:
        """
        The number of merges and noises the function fuses, i.e. of its
        outputs not reached exactly once, so that a permutation counts zero.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert Merge(x).size == Noise(x).size == 1
        >>> assert Function(x @ y, [0, 0]).size == 2
        """
        counts, _ = self.func.inside.factorise()
        return sum(n != 1 for n in counts)

    def setoid(self):
        if self.is_identity:
            return (), self.dom, self.cod
        return factory_key(type(self)), self.cod, tuple(self.func.inside)

    def to_drawing(self):
        """ Draw the permutation of the inputs, then the merges. """
        from discopy.drawing import Drawing
        counts, perm = self.func.inside.factorise()
        merges = Drawing.id().tensor(*(
            self.merge_factory(self.cod[j:j + 1], n).to_drawing() if n != 1
            else Drawing.id(self.cod[j:j + 1].to_drawing())
            for j, n in enumerate(counts)))
        return Drawing.permutation(perm.dagger(), [
            self.dom[i:i + 1].to_drawing() for i in range(len(self.dom))])\
            >> merges

    def to_tree(self) -> dict:
        """
        Serialise a function, see :func:`~discopy.utils.dumps`.

        >>> from discopy.utils import dumps, loads
        >>> x, y = Ty('x'), Ty('y')
        >>> assert loads(dumps(Function(x @ y, [1, 0, 0])))\\
        ...     == Function(x @ y, [1, 0, 0])
        """
        return dict(factory=factory_name(type(self)),
                    cod=self.cod.to_tree(), func=list(self.func.inside))

    @classmethod
    def from_tree(cls, tree: dict) -> Function:
        return cls(from_tree(tree['cod']), tree['func'])

    def dagger(self) -> Diagram:
        """
        The cofunction of the same list, when the category is also Markov.

        >>> Merge(Ty('x')).dagger()
        Traceback (most recent call last):
            ...
        discopy.utils.AxiomError: Merge(x) has no dagger: comarkov.Diagram \
is not a dagger category.
        """
        if not issubclass(self.ar, MarkovCategory):
            raise AxiomError(messages.NOT_A_DAGGER.format(
                self, factory_name(self.ar)))
        return self.ar.cofunction_factory(self.cod, list(self.func.inside))

    def fuse(self, other: Function) -> Diagram:
        """
        The composite with another function as one function, i.e. the
        identity diagram when it is the identity.

        Parameters:
            other : The function to compose with.

        >>> x = Ty('x')
        >>> assert (Noise(x) @ x).fuse(Merge(x)) == Id(x)
        """
        assert_iscomposable(self, other)
        return self.ar.from_function(
            (self.func >> other.func).inside, other.cod)

    def tensor(self, *others):
        """
        Tensoring plumbing with plumbing gives one wider function, the
        dual of :meth:`~discopy.markov.Cofunction.tensor`.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert Merge(x).tensor(y, Noise(x))\\
        ...     == Function(x @ y @ x, [0, 0, 1])
        """
        funcs, cod, plumbing = [self.func], self.cod, 0
        while plumbing < len(others) and (
                isinstance(others[plumbing], monoidal.Ty)
                or isinstance(others[plumbing], Function)
                and self.ar.layer_factory.is_plumbing_box(others[plumbing])
                or isinstance(others[plumbing], Diagram)
                and not others[plumbing].inside):
            other, plumbing = others[plumbing], plumbing + 1
            typ = other if isinstance(other, monoidal.Ty) else other.cod
            funcs.append(
                other.func  # ty: ignore[invalid-argument-type]
                if isinstance(other, Function)
                else op.Comarkov.id(len(typ)))
            cod = cod @ typ
        result = self if len(funcs) == 1 else self.ar.from_function(
            funcs[0].tensor(*funcs[1:]).inside, cod)
        rest = others[plumbing:]
        return result if not rest else result.ar.tensor(result, *rest)

    def __rmatmul__(self, other):
        if not isinstance(other, monoidal.Ty):
            return super().__rmatmul__(other)
        func = op.Comarkov.id(len(other)) @ self.func
        return self.ar.from_function(func.inside, other @ self.cod)

    def __repr__(self):
        return f"{factory_name(type(self))}"\
            f"({self.cod!r}, {list(self.func.inside)})"

    def __str__(self):
        return f"Function({self.cod}, {list(self.func.inside)})"


Layer.plumbing = (monoidal.Ty, Function)


class Permutation(symmetric.Permutation, Box):
    """
    A permutation in a comarkov category, i.e. a bijective
    :class:`Function`, registered as a virtual subclass so that it keeps
    the constructor of :class:`~discopy.symmetric.Permutation`: input ``i``
    goes to the output that reads it.

    Parameters:
        dom (monoidal.Ty) : The domain, i.e. the wires to permute.
        perm : The permutation as a :class:`finset.Permutation` or a list.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> assert isinstance(Swap(x, y), Function)
    >>> assert Swap(x, y) @ Merge(x) == Function(y @ x @ x, [1, 0, 2, 2])
    """
    func = property(lambda self: op.Comarkov(
        finset.Cofunction(  # ty: ignore[invalid-argument-type]
            list(self.perm.dagger()),
            finset.Nat(len(self.cod)), finset.Nat(len(self.dom)))))
    fuse, tensor = Function.fuse, Function.tensor


Function.register(Permutation)


class Swap(Permutation, symmetric.Swap, BinaryBoxConstructor, Box):
    """
    Symmetric swap in a comarkov diagram.

    Parameters:
        left (monoidal.Ty) : The type on the top left and bottom right.
        right (monoidal.Ty) : The type on the top right and bottom left.
    """


class Merge(Function):
    """
    The merge of an atomic type :code:`x` some :code:`n` number of times,
    i.e. the :class:`Function` onto one wire that ``n`` inputs go to.

    Parameters:
        x : The type of wires to merge.
        n : The number of wires to merge, or the function ``[0] * n``
            when a :class:`Function` constructs it.
    """
    def __init__(self, x: monoidal.Ty, n: int = 2):
        assert_isatomic(x, monoidal.Ty)
        n = len(n) if isinstance(n, Sized) else index(n)
        if n < 0:
            raise ValueError(f"A merge count is non-negative, got n={n}.")
        name = f"Merge({x}" + ("" if n == 2 else f", {n}") + ")"
        Box.__init__(self, name, dom=x ** n, cod=x,
                     draw_as_spider=True, color="black", drawing_name="")

    def __new__(cls, x: monoidal.Ty, n: int = 2):
        n = len(n) if isinstance(n, Sized) else index(n)
        return super().__new__(cls) if n else\
            cls.noise_factory.__new__(cls.noise_factory, x)

    def __getnewargs__(self):
        """
        The arguments of :meth:`__new__`, which a pickle needs.

        >>> from pickle import dumps, loads
        >>> x = Ty('x')
        >>> assert loads(dumps(Merge(x))) == Merge(x)
        >>> assert loads(dumps(Noise(x))) == Noise(x)
        """
        return self.cod, len(self.dom)

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the merge of two or three copies of an atomic type.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        from hypothesis import strategies as st

        return st.builds(
            cls, cls.atomic_strategy(types), st.sampled_from((2, 3)))

    func = property(lambda self: op.Comarkov(
        finset.Cofunction.copy(
            1, len(self.dom))))  # ty: ignore[invalid-argument-type]

    def to_drawing(self):
        return super(Function, self).to_drawing()

    def to_tree(self) -> dict:
        return super(Function, self).to_tree()

    def __repr__(self):
        return (
            factory_name(type(self)) + f"({repr(self.cod)}, {len(self.dom)})")

    def __str__(self):
        return self.name

    @classmethod
    def from_tree(cls, tree: dict) -> Merge:
        return cls(from_tree(tree['cod']), len(from_tree(tree['dom'])))


class Noise(Merge):
    """
    The noise on an atomic type :code:`x`, i.e. the merge of no copy: the
    state every object of a comarkov category carries, dual to the effect
    :class:`~discopy.markov.Discard` every object of a Markov category
    carries. "The time reversal of a causal theory is eternal noise"
    (toumix, 2026-10-17).

    Parameters:
        x : The type of the noise.
    """
    def __init__(self, x: monoidal.Ty, n: int = 0):
        super().__init__(x, n)
        if self.dom:
            raise ValueError(f"A noise has no copies, got n={len(self.dom)}.")

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the noise on an atomic type.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        return cls.atomic_strategy(types).map(cls)


class Sum(symmetric.Sum, Box):
    """
    A comarkov sum is a symmetric sum and a comarkov box.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.
    """


class Functor(symmetric.Functor):
    """
    A comarkov functor is a symmetric functor that preserves merges.

    Parameters:
        ob_map (Mapping[monoidal.Ty, monoidal.Ty]) :
            Map from :class:`monoidal.Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) :
            The codomain, :code:`Diagram` by default.

    Example
    -------

    We build a functor into Python functions with the disjoint union as
    tensor, where the merge of a type is the codiagonal: whichever side its
    input comes from, it comes out the same.

    >>> from discopy.python import additive
    >>> x = Ty('x')
    >>> f, g = Box('f', x, x), Box('g', x, x)
    >>> F = Functor({x: int}, {f: lambda n: n + 1, g: lambda n: 2 * n},
    ...             cod=additive.Function)
    >>> assert F(f @ g >> Merge(x))(41, 0) == 42
    >>> assert F(f @ g >> Merge(x))(21, 1) == 42
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Merge) and hasattr(self.cod, "merge"):
            return self.cod.merge(self(other.cod), len(other.dom))
        if isinstance(other, Function) and hasattr(
                self.cod.ar, "function_factory")\
                and not isinstance(other, symmetric.Permutation):
            sizes = [finset.Nat(len(self(x))) for x in other.cod]
            return self.cod.ar.from_function(finset.Cofunction.cofunction(
                other.func.inside, sizes).inside, self(other.cod))
        if isinstance(other, Function) and hasattr(self.cod, "merge")\
                and not isinstance(other, symmetric.Permutation):
            function = getattr(self.cod, "function", None)\
                or ComarkovCategory.function.__func__.__get__(self.cod)
            return function(  # ty: ignore[invalid-argument-type]
                list(other.func.inside), list(map(self, other.cod)))
        return super().__call__(other)


CMap = cmap.CMap[Diagram]

Diagram.box_factory = Box
Diagram.functor_factory = Functor
Hypergraph = hypergraph.Hypergraph[Diagram]
Diagram.merge_factory = Merge
Diagram.function_factory = Function
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.noise_factory = Noise
Diagram.sum_factory = Sum
Id = Diagram.id


class Equation(symmetric.Equation):
    """ The :class:`symmetric.Equation` of comarkov diagrams. """
    up_to = staticmethod(Diagram.to_hypergraph)


TermBase, Variable, Constant, Application, Kappa = kappa_calculus(
    Diagram)
Term = Variable | Constant | Application | Kappa


Bubble = Box.from_args
