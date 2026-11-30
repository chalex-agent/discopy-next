"""
Polynomial species and their Boltzmann samplers.

A :class:`Species` is a term of the free commutative rig on atoms and
references: an :class:`Atom`, a :class:`Ref` to a class of a
:class:`System`, a :class:`Sum` of terms and a :class:`Product` of terms,
with ``Sum()`` the species with no structure and ``Product()`` the one with
one empty structure. Its terms are a :class:`~discopy.abc.Rig` up to their
:meth:`Species.polynomial`, their image in the free commutative rig of
:class:`Polynomial`. A system is a polynomial functor, one term per class,
and the structures of a class are those of its least fixed point, e.g. the
binary trees ``System(T=Atom("leaf") + Atom("node") * Ref("T") * Ref("T"))``.

A structure is a nested value: the name of an atom, a tuple of the
structures of the factors of a product, and the structure of the summand of
a sum that it chose.

A term is read in any rig by the rig homomorphism that sends its atoms and
its references where it is told, see :meth:`Species.fold`:

* its normal form :meth:`Species.polynomial`, in :class:`Polynomial`;
* its generating function :meth:`System.value`, in :class:`Real`: the least
  fixed point at a weight for each atom, the sum of the weights of its
  structures, each the product of the weights of its atoms;
* its Boltzmann sampler :meth:`System.sample`, in random structures: a sum
  chooses a summand with probability its share of the value, a product draws
  its factors one after the other, so that a structure is drawn with
  probability its weight over the value of its class.

:meth:`System.strategy` is the sampler with Hypothesis' choices as its
coins: a choice shrinks towards the first summand. A sampler can draw an
unbounded structure, so it is given a ``cap``: past it, a sum chooses only
among its summands that refer to no class, which ends the structure.

A system with one class is *simply generated*: its Boltzmann law is the
Galton-Watson tree whose node is each summand with probability its share,
and :func:`trees` tunes one in closed form to a mean number of leaves and of
nodes. It is the law of the derivations a free category draws its terms
from, see :meth:`~discopy.cat.Arrow.search`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Species
    Atom
    Ref
    Sum
    Product
    System
    Polynomial
    Real

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        trees
        tilted
"""

from __future__ import annotations

import math
from bisect import bisect_left, bisect_right
from collections import Counter
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from itertools import accumulate, product
from typing import TYPE_CHECKING, Any

from discopy.abc import Rig
from discopy.testable import Equation as AbstractEquation

if TYPE_CHECKING:
    from hypothesis import strategies as st

CAP = 32
""" The number of classes a structure unfolds before it is ended. """

VARIABLES = ("a", "b", "c")
""" The names a generated polynomial or species is written in. """


class Real(float, Rig["Real"]):
    """
    A non-negative real number, the rig of generating functions: its sum
    and its product are those of floats, which are exact on the integers
    it is generated from.

    >>> Real(2) * Real(3) + Real.one()
    Real(7.0)
    """
    def __repr__(self):
        return f"Real({float(self)!r})"

    @classmethod
    def zero(cls) -> Real:
        return cls(0.)

    @classmethod
    def one(cls) -> Real:
        return cls(1.)

    def __add__(self, other) -> Real:
        return Real(float(self) + float(other))

    def __mul__(self, other) -> Real:
        return Real(float(self) * float(other))

    @classmethod
    def strategy(cls, **_) -> st.SearchStrategy[Real]:
        """ Generate small integers, on which floats are exact. """
        from hypothesis import strategies as st

        return st.integers(0, 16).map(cls)


@dataclass(frozen=True)
class Polynomial(Rig["Polynomial"]):
    """
    A polynomial in named variables with natural coefficients, the free
    commutative rig on its variables: its ``terms`` are pairs of a monomial,
    a sorted tuple of names, and a positive coefficient, sorted.

    >>> a, b = Polynomial.variable("a"), Polynomial.variable("b")
    >>> print((a + b) * (a + b))
    a a + 2 a b + b b
    """
    terms: tuple[tuple[tuple[str, ...], int], ...] = ()

    @classmethod
    def of(cls, coefficients: Mapping[tuple[str, ...], int]) -> Polynomial:
        """ The polynomial of the given coefficients, by monomial. """
        return cls(tuple(sorted(
            (monomial, n) for monomial, n in coefficients.items() if n)))

    @classmethod
    def variable(cls, name: str) -> Polynomial:
        """ The polynomial of one variable. """
        return cls((((name, ), 1), ))

    @classmethod
    def zero(cls) -> Polynomial:
        return cls()

    @classmethod
    def one(cls) -> Polynomial:
        return cls((((), 1), ))

    def __add__(self, other: Polynomial) -> Polynomial:
        return Polynomial.of(Counter(dict(self.terms)) + Counter(
            dict(other.terms)))

    def __mul__(self, other: Polynomial) -> Polynomial:
        result: Counter = Counter()
        for (x, m), (y, n) in product(self.terms, other.terms):
            result[tuple(sorted(x + y))] += m * n
        return Polynomial.of(result)

    def __str__(self):
        return " + ".join(
            " ".join(([str(n)] if n != 1 or not x else []) + list(x))
            for x, n in self.terms) or "0"

    @classmethod
    def strategy(cls, **_) -> st.SearchStrategy[Polynomial]:
        """ Generate sums of products of :data:`VARIABLES`, zero and one. """
        from hypothesis import strategies as st

        leaves = st.sampled_from(
            [cls.zero(), cls.one(), *map(cls.variable, VARIABLES)])
        return st.recursive(leaves, lambda terms: st.tuples(
            terms, terms, st.booleans()).map(
                lambda x: x[0] + x[1] if x[2] else x[0] * x[1]),
            max_leaves=6)


class Species(Rig["Species"]):
    """
    A term of the free commutative rig on atoms and references, with ``+``
    as its sum and ``*`` as its product, equal to another as a rig element
    when they have the same :meth:`polynomial`.

    >>> leaf, node, T = Atom("leaf"), Atom("node"), Ref("T")
    >>> print(leaf + node * T * T)
    leaf + node * T * T
    >>> assert Species.Equation(leaf * T + node, node + T * leaf)
    """
    @classmethod
    def Equation(cls, *terms) -> AbstractEquation:
        return AbstractEquation(*terms, up_to=cls.polynomial)

    @classmethod
    def zero(cls) -> Species:
        return Sum()

    @classmethod
    def one(cls) -> Species:
        return Product()

    def __add__(self, other: Species) -> Species:
        return Sum(*self.summands, *other.summands)

    def __mul__(self, other: Species) -> Species:
        return Product(*self.factors, *other.factors)

    @property
    def summands(self) -> tuple[Species, ...]:
        """ The terms of a sum, the term itself otherwise. """
        return (self, )

    @property
    def factors(self) -> tuple[Species, ...]:
        """ The terms of a product, the term itself otherwise. """
        return (self, )

    @property
    def refs(self) -> frozenset[str]:
        """ The classes the term refers to. """
        return frozenset()

    def fold(self, atom: Callable, ref: Callable, rig: type[Rig]):
        """
        The image of the term under the homomorphism into ``rig`` that sends
        an atom to ``atom(name)`` and a reference to ``ref(name)``: a sum to
        the sum of the images of its terms, a product to their product.
        """
        raise NotImplementedError

    def polynomial(self) -> Polynomial:
        """
        The normal form of the term: its image in the free commutative rig,
        an atom and a reference ``T`` being the variables named ``atom`` and
        ``Ref(T)``.

        >>> print((Atom("a") + Ref("T")) * Atom("a"))
        (a + T) * a
        >>> print(((Atom("a") + Ref("T")) * Atom("a")).polynomial())
        Ref(T) a + a a
        """
        return self.fold(Polynomial.variable, lambda name: Polynomial.variable(
            f"Ref({name})"), Polynomial)

    @classmethod
    def strategy(cls, **_) -> st.SearchStrategy[Species]:
        """ Generate sums and products of atoms named after
        :data:`VARIABLES`, a reference, zero and one. """
        from hypothesis import strategies as st

        leaves = st.sampled_from([
            cls.zero(), cls.one(), Ref("T"), *map(Atom, VARIABLES)])
        return st.recursive(leaves, lambda terms: st.tuples(
            terms, terms, st.booleans()).map(
                lambda x: x[0] + x[1] if x[2] else x[0] * x[1]),
            max_leaves=6)


@dataclass(frozen=True)
class Atom(Species):
    """ An atom, the structure of size one, named ``name``. """
    name: str

    def __str__(self):
        return self.name

    def fold(self, atom, ref, rig):
        return atom(self.name)


@dataclass(frozen=True)
class Ref(Species):
    """ A structure of the class ``name`` of the system. """
    name: str

    def __str__(self):
        return self.name

    @property
    def refs(self) -> frozenset[str]:
        return frozenset({self.name})

    def fold(self, atom, ref, rig):
        return ref(self.name)


@dataclass(frozen=True, init=False)
class Sum(Species):
    """ A structure of one of the ``terms``, the first by default. """
    terms: tuple[Species, ...]

    def __init__(self, *terms: Species):
        object.__setattr__(self, "terms", terms)

    @property
    def summands(self):
        return self.terms

    @property
    def refs(self):
        return frozenset().union(*(term.refs for term in self.terms))

    def __str__(self):
        return " + ".join(map(str, self.terms)) or "0"

    def fold(self, atom, ref, rig):
        return rig.sum(term.fold(atom, ref, rig) for term in self.terms)


@dataclass(frozen=True, init=False)
class Product(Species):
    """ A structure of each of the ``terms``, in order. """
    terms: tuple[Species, ...]

    def __init__(self, *terms: Species):
        object.__setattr__(self, "terms", terms)

    @property
    def factors(self):
        return self.terms

    @property
    def refs(self):
        return frozenset().union(*(term.refs for term in self.terms))

    def __str__(self):
        return " * ".join(
            f"({term})" if isinstance(term, Sum) else str(term)
            for term in self.terms) or "1"

    def fold(self, atom, ref, rig):
        return rig.product(term.fold(atom, ref, rig) for term in self.terms)


class System(dict[str, Species]):
    """
    A system of polynomial species: a term for each class, which its
    references are read in.

    >>> T = Ref("T")
    >>> trees = System(T=Atom("leaf") + Atom("node") * T * T)
    >>> round(trees.value({"leaf": .2, "node": 1})["T"], 6)
    0.276393
    """
    def evaluate(self, term: Species, weights: Mapping[str, float],
                 values: Mapping[str, float]) -> float:
        """ The value of a term, its atoms and its classes at ``weights`` and
        ``values``. """
        return term.fold(lambda name: Real(weights[name]),
                         lambda name: Real(values[name]), Real)

    def value(self, weights: Mapping[str, float], tol: float = 1e-12,
              steps: int = 100_000) -> dict[str, float]:
        """
        The generating function of each class at ``weights``: its least
        fixed point, the limit of the iteration from zero, which raises
        :class:`ArithmeticError` where it diverges, i.e. past the
        singularity.
        """
        values = dict.fromkeys(self, 0.)
        for _ in range(steps):
            new = {name: self.evaluate(term, weights, values)
                   for name, term in self.items()}
            if any(not math.isfinite(x) or x > 1 / tol for x in new.values()):
                break
            gap = max(abs(new[name] - values[name]) for name in self)
            if gap <= tol * max(1., *new.values()):
                return new
            values = new
        raise ArithmeticError(f"no fixed point at {dict(weights)}")

    def means(self, name: str, weights: Mapping[str, float],
              step: float = 1e-5) -> dict[str, float]:
        """
        The mean number of each atom in a structure of the class ``name``:
        the derivative of the logarithm of its value in the logarithm of the
        weight of the atom, by central differences.
        """
        def log_value(atom, sign):
            moved = dict(weights, **{atom: weights[atom] * math.exp(
                sign * step)})
            return math.log(self.value(moved)[name])
        return {atom: (log_value(atom, 1) - log_value(atom, -1)) / (2 * step)
                for atom in weights}

    def sample(self, name: str, weights: Mapping[str, float],
               choose: Callable[[list[float]], int], cap: int = CAP):
        """
        A structure of the class ``name``, its choices made by ``choose``,
        which takes the weights of the summands of a sum and returns the
        index of one, at random with probability its share and never one of
        share zero, e.g.
        ``lambda weights: random.choices(range(len(weights)), weights)[0]``;
        past ``cap`` classes unfolded, a sum chooses among its summands that
        refer to no class.

        >>> T = Ref("T")
        >>> trees = System(T=Atom("leaf") + Atom("node") * T * T)
        >>> trees.sample("T", {"leaf": .2, "node": 1}, lambda w: 0)
        'leaf'
        >>> last = lambda shares: max(i for i, x in enumerate(shares) if x)
        >>> trees.sample("T", {"leaf": .2, "node": 1}, last, cap=2)
        ('node', 'leaf', 'leaf')
        """
        values, unfolded = self.value(weights), 0

        def unfold(term):
            nonlocal unfolded
            if isinstance(term, Atom):
                return term.name
            if isinstance(term, Ref):
                unfolded += 1
                return unfold(self[term.name])
            if isinstance(term, Product):
                return tuple(unfold(t) for t in term.terms)
            shares = [self.evaluate(t, weights, values)
                      if unfolded < cap or not t.refs else 0.
                      for t in term.terms]
            return unfold(term.terms[choose(shares)])
        return unfold(Ref(name))

    def strategy(self, name: str, weights: Mapping[str, float],
                 cap: int = CAP) -> st.SearchStrategy[Any]:
        """
        The Boltzmann sampler of the class ``name`` with Hypothesis' choices
        as its coins, see :meth:`sample`: a choice draws fair bits, each
        halving an interval of the unit, until it lies in the share of one
        summand. This is exact, and all-false bits, which Hypothesis shrinks
        towards, choose the first summand. Hypothesis does not draw integers
        uniformly, so a choice by one integer would not be a Boltzmann law.
        """
        from hypothesis import strategies as st

        def choose(draw):
            def choice(shares):
                sums = list(accumulate(shares))
                bounds, low, high = [x / sums[-1] for x in sums], 0., 1.
                while True:
                    cell = bisect_right(bounds, low)
                    if cell == bisect_left(bounds, high):
                        return cell
                    middle = (low + high) / 2
                    if draw(st.booleans()):
                        low = middle
                    else:
                        high = middle
            return choice

        return st.composite(lambda draw: self.sample(
            name, weights, choose(draw), cap))()


def trees(arities: Mapping[str, int], leaves: float, nodes: float,
          kinds: tuple[str, ...] = ("leaf", ), tilt: float = 4.
          ) -> tuple[System, dict[str, float]]:
    """
    The simply generated trees whose nodes are the names of ``arities``,
    each with that many children, and whose other leaves are the atoms named
    ``kinds``, i.e. the class ``T`` of
    ``System(T=Atom("leaf") + Atom(r) * T * ... * T + ...)``, and the
    weights at which a tree has ``leaves`` such leaves and ``nodes`` nodes
    on average, the leaves split evenly between the kinds.

    The law is the Galton-Watson tree whose node is a leaf with probability
    ``p = leaves / n`` with ``n = leaves + nodes``, and ``r`` with probability
    ``(1 - p) x ** k_r / sum(x ** k_s)``. A tree has ``n`` nodes and leaves
    on average when a node has ``m = 1 - 1 / n`` children on average, so the
    tilt ``x`` is found by bisection where the mean arity is ``m / (1 - p)``.
    It stays within ``[1 / tilt, tilt]``, so that every node keeps a share:
    a target out of reach moves the size, not the shares. The weights are
    then those at which ``T = x``: ``p x`` for the leaves, ``P(r) x ** (1 -
    k)`` for ``r``.

    >>> system, weights = trees({"ax": 0, "cut": 2}, leaves=1.5, nodes=2)
    >>> means = system.means("T", weights)
    >>> round(means["leaf"], 3), round(means["ax"] + means["cut"], 3)
    (1.5, 2.0)
    """
    system = System(T=Sum(*map(Atom, kinds), *(
        Product(Atom(name), *[Ref("T")] * k) for name, k in arities.items())))
    if not arities:
        return system, dict.fromkeys(kinds, 1. / len(kinds))
    ks = list(arities.values())
    p = leaves / (leaves + nodes)
    x = tilted(ks, (1 - 1 / (leaves + nodes)) / (1 - p), tilt)
    shares = [x ** k for k in ks]
    weights = dict.fromkeys(kinds, p * x / len(kinds))
    for (name, k), share in zip(arities.items(), shares):
        weights[name] = (1 - p) * share / sum(shares) * x ** (1 - k)
    return system, weights


def tilted(arities: list[int], mean: float, tilt: float) -> float:
    """
    The tilt ``x`` within ``[1 / tilt, tilt]`` at which the mean of the
    ``arities``, each weighted ``x ** k``, is ``mean``, or the nearest bound,
    by bisection of its logarithm, the mean being increasing in ``x``.

    >>> round(tilted([0, 2], mean=1., tilt=4.), 6)
    1.0
    """
    def mean_arity(log_x):
        shares = [math.exp(k * log_x) for k in arities]
        return sum(k * s for k, s in zip(arities, shares)) / sum(shares)

    low, high = -math.log(tilt), math.log(tilt)
    if min(arities) == max(arities):
        return 1.
    for _ in range(60):
        middle = (low + high) / 2
        low, high = (middle, high) if mean_arity(middle) < mean\
            else (low, middle)
    return math.exp((low + high) / 2)
