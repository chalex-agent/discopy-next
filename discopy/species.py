# -*- coding: utf-8 -*-

"""
Generalised species of structures :cite:p:`FioreEtAl08`, the arrows of a
cartesian category whose objects are lists of sorts.

A species ``F : A -> B`` gives, for each output sort in ``B``, the
structures it builds on finite sets of labels, one set for each input
position in ``A``, with the relabellings between them. Every finite set with
an action of a group splits into orbits, so a species is a sum of molecular
terms ``X^k/H``: the structures on ``k`` labels, ``k[i]`` of them for input
``i``, identified up to a group ``H`` of the permutations that keep each
label with its input, given up to conjugacy, see :class:`Monomial`. A
polynomial functor is a sum of terms with trivial groups.

A species holds the homogeneous part of each total degree, read once from a
generator and kept, so that it may be infinite. Composition ``>>`` is
substitution, the tensor ``@`` puts lists of sorts side by side, and copy
and discard are natural, so that species form a
:class:`~discopy.abc.CartesianCategory`. The sum ``+`` of parallel species
is not an enrichment: substitution distributes over it on the left only.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Monomial
    Species

Example
-------
Non-empty lists ``L`` and non-empty sets ``E`` of one sort ``x``:

>>> x = Ty("x")
>>> lists = Species.lazy(x, x, lambda n: (
...     {Monomial((n, )): 1} if n else {}, ))
>>> sets = Species.lazy(x, x, lambda n: (
...     {Monomial.symmetric(n): 1} if n else {}, ))
>>> print(sets)
x + x**2/<2> + x**3/<6> + ...

Lists of non-empty sets are the ordered set partitions, counted by the
Fubini numbers once the structures are labelled:

>>> print((sets >> lists).count()[0])
x + 3*x**2 + 13*x**3 + ...

The Cauchy product is derived from copy, the tensor and :meth:`Species.times`:

>>> pairs = Species.copy(x) >> sets @ sets >> Species.times(x)
>>> print(pairs.count()[0])
2*x**2 + 6*x**3 + ...
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from functools import cache
from itertools import count, permutations, product
from math import factorial, prod
from typing import Any, ClassVar

from discopy.abc import CartesianCategory
from discopy.monoidal import Ty
from discopy.scalar import Exponential, Natural, Polynomial, monomial
from discopy.testable import Equation as AbstractEquation
from discopy.utils import assert_isinstance, assert_iscomposable

type Perm = tuple[int, ...]
""" A permutation of ``range(n)``, sending ``i`` to ``p[i]``. """

type Part = tuple[tuple[Monomial, int], ...]
""" A finite sum of monomials of one degree, with their multiplicities. """

NOT_GUARDED = "Cannot substitute a species with a constant term into an "\
    "infinite one: {}."
NOT_SORT_PRESERVING = "Expected permutations of {} slots that keep each "\
    "slot with its input, got {}."
DUPLICATE_NAMES = "Expected inputs with distinct names, got {}."
INFINITE = "Cannot evaluate an infinite species without a degree."


def then(p: Perm, q: Perm) -> Perm:
    """
    The permutation ``p`` then ``q``.

    >>> then((1, 0, 2), (0, 2, 1))
    (2, 0, 1)
    """
    return tuple(q[i] for i in p)


def inverse(p: Perm) -> Perm:
    """
    The inverse of a permutation.

    >>> inverse((1, 2, 0))
    (2, 0, 1)
    """
    result = [0] * len(p)
    for i, j in enumerate(p):
        result[j] = i
    return tuple(result)


@cache
def closure(generators: frozenset[Perm], size: int) -> frozenset[Perm]:
    """
    The group of permutations of ``range(size)`` that ``generators``
    generate.

    >>> sorted(closure(frozenset({(1, 2, 0)}), 3))
    [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    """
    identity = tuple(range(size))
    group, frontier = {identity}, [identity]
    while frontier:
        new = []
        for p in frontier:
            for g in generators:
                if (q := then(p, g)) not in group:
                    group.add(q)
                    new.append(q)
        frontier = new
    return frozenset(group)


def offsets(exponent: Sequence[int]) -> tuple[int, ...]:
    """
    The first slot of each input, the slots being in the order of the inputs.

    >>> offsets((2, 0, 1))
    (0, 2, 2)
    """
    return tuple(sum(exponent[:i]) for i in range(len(exponent)))


def sorts(exponent: Sequence[int]) -> tuple[int, ...]:
    """
    The input of each slot.

    >>> sorts((2, 0, 1))
    (0, 0, 2)
    """
    return tuple(i for i, k in enumerate(exponent) for _ in range(k))


def relabellings(exponent: Sequence[int]) -> Iterator[Perm]:
    """
    The permutations of the slots that keep each slot with its input.

    >>> list(relabellings((1, 2)))
    [(0, 1, 2), (0, 2, 1)]
    """
    for parts in product(*(
            permutations(range(start, start + k))
            for start, k in zip(offsets(exponent), exponent))):
        yield tuple(i for part in parts for i in part)


@cache
def canonical(exponent: tuple[int, ...], group: frozenset[Perm]
              ) -> tuple[Perm, ...]:
    """
    The least conjugate of a group by the relabellings, sorted, which two
    groups share exactly when they are conjugate. It is computed by
    enumerating the relabellings, except for the trivial and the full group,
    which are their own conjugates.

    >>> canonical((2, ), frozenset({(0, 1)}))
    ((0, 1),)
    """
    if len(group) in (1, prod(map(factorial, exponent))):
        return tuple(sorted(group))
    return min(tuple(sorted(then(then(inverse(s), h), s) for h in group))
               for s in relabellings(exponent))


def embed(p: Perm, slots: Sequence[int], size: int) -> Perm:
    """
    The permutation ``p`` of ``slots`` as one of ``range(size)``.

    >>> embed((1, 0), (1, 3), 4)
    (0, 3, 2, 1)
    """
    result = list(range(size))
    for i, j in enumerate(p):
        result[slots[i]] = slots[j]
    return tuple(result)


@dataclass(frozen=True, order=True)
class Monomial:
    """
    A molecular species ``X^k/H``: the structures on ``k[i]`` labels for
    each input ``i``, identified up to a group ``H`` of permutations of the
    slots, which are in the order of the inputs and are each kept with
    their input. The group is closed and replaced by its least conjugate,
    see :func:`canonical`, so that conjugate groups give equal monomials.

    Parameters:
        exponent : The number of labels of each input.
        stabiliser : Generators of the group, trivial by default.

    Example
    -------
    The cyclic orders on three labels are lists up to rotation, and
    rotating the other way generates the same group:

    >>> cycles = Monomial((3, ), [(1, 2, 0)])
    >>> assert cycles == Monomial((3, ), [(2, 0, 1)])
    >>> cycles.order, cycles.count()
    (3, 2)
    >>> print(cycles.derivative(0))
    [Monomial((2,), ((0, 1),))]
    """
    exponent: tuple[int, ...]
    stabiliser: tuple[Perm, ...] = ()

    def __post_init__(self):
        exponent = tuple(map(int, self.exponent))
        size, kinds = sum(exponent), sorts(exponent)
        generators = frozenset(map(tuple, self.stabiliser))
        for g in generators:
            if sorted(g) != list(range(size))\
                    or any(kinds[i] != kinds[j] for i, j in enumerate(g)):
                raise ValueError(NOT_SORT_PRESERVING.format(size, g))
        object.__setattr__(self, "exponent", exponent)
        object.__setattr__(self, "stabiliser", canonical(
            exponent, closure(generators, size)))

    @classmethod
    def symmetric(cls, *exponent: int) -> Monomial:
        """
        The sets, i.e. every relabelling identified.

        >>> Monomial.symmetric(1, 1).order, Monomial.symmetric(3).order
        (1, 6)
        """
        return cls(exponent, tuple(relabellings(exponent)))

    @property
    def degree(self) -> int:
        """ The number of labels. """
        return sum(self.exponent)

    @property
    def order(self) -> int:
        """ The order of the group. """
        return len(self.stabiliser)

    def count(self) -> int:
        """ The number of structures on a fixed set of labels. """
        return prod(map(factorial, self.exponent)) // self.order

    def derivative(self, i: int) -> list[Monomial]:
        """
        The structures with one more label of the input ``i``, the one
        marked: one term for each orbit of the slots of ``i``, whose group is
        the stabiliser of a slot in it.
        """
        size, start = self.degree, offsets(self.exponent)[i] if self else 0
        seen, result = set(), []
        for p in range(start, start + self.exponent[i]):
            if p in seen:
                continue
            seen |= {h[p] for h in self.stabiliser}
            shift = lambda j, p=p: j - (j > p)
            result.append(type(self)(
                tuple(k - (j == i) for j, k in enumerate(self.exponent)),
                [tuple(shift(h[j]) for j in range(size) if j != p)
                 for h in self.stabiliser if h[p] == p]))
        return result

    def orbits(self, sets: Sequence[Sequence]) -> set[tuple]:
        """
        The structures on the given sets of labels, one for each input, each
        as the least tuple of labels in its orbit.

        >>> len(Monomial.symmetric(2).orbits(["ab"]))
        3
        """
        return {min(tuple(t[inverse(h)[i]] for i in range(len(t)))
                    for h in self.stabiliser)
                for t in product(*(sets[i] for i in sorts(self.exponent)))}

    def __bool__(self):
        return bool(self.exponent)

    def __repr__(self):
        return f"Monomial({self.exponent!r}, {self.stabiliser!r})"

    def to_str(self, names: Sequence[str]) -> str:
        """ The monomial in the given names, its group by its order. """
        powers = [x if k == 1 else f"{x}**{k}"
                  for x, k in zip(names, self.exponent) if k]
        group = "" if self.order == 1 else f"/<{self.order}>"
        return ("*".join(powers) or "1") + group


def freeze(counter: Mapping[Monomial, int]) -> Part:
    """
    A finite sum of monomials as a part, in normal form: the terms of more
    labels of the first inputs first, with no zero multiplicity.

    >>> freeze({Monomial((0, 1)): 1, Monomial((1, 0)): 2, Monomial((2, )): 0})
    ((Monomial((1, 0), ((0,),)), 2), (Monomial((0, 1), ((0,),)), 1))
    """
    return tuple(sorted(
        ((m, n) for m, n in counter.items() if n),
        key=lambda term: (tuple(-k for k in term[0].exponent), term)))


@dataclass(eq=False)
class Species(CartesianCategory):
    """
    A species from a list of input sorts ``dom`` to a list of output sorts
    ``cod``, given by a generator of its homogeneous parts: for each total
    degree, a :obj:`Part` for each output.

    Parameters:
        dom : The input sorts.
        cod : The output sorts.
        series : A function returning an iterator of parts.
        degree : The degree past which every part is zero, ``None`` for a
            species not known to be finite.

    Two infinite species are equal only when they are one object: the laws
    compare species up to their parts of degree at most :attr:`DEGREE`, see
    :meth:`Equation`. Finite species compare exactly.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> f = Species.of(x @ y, x, {Monomial((1, 1)): 1, Monomial((0, 2)): 2})
    >>> print(f)
    x*y + 2*y**2
    >>> g = Species.of(x, x @ y, {Monomial.symmetric(2): 1}, {})
    >>> print(g >> f)
    0
    >>> h = Species.of(x, x @ y, {Monomial((1, )): 1}, {Monomial((1, )): 1})
    >>> print(h >> f)
    3*x**2
    >>> assert h >> f == Species.of(x, x, {Monomial((2, )): 3})
    """
    dom: Ty
    cod: Ty
    series: Callable[[], Iterator[tuple[Mapping[Monomial, int], ...]]]
    degree: int | None = None
    ob: ClassVar[Any] = Ty
    DEGREE: ClassVar[int] = 4
    """ The degree up to which the laws compare species. """
    REPR_DEGREE: ClassVar[int] = 3
    """ The degree up to which the representation shows a species. """

    def __post_init__(self):
        assert_isinstance(self.dom, Ty)
        assert_isinstance(self.cod, Ty)
        self.parts: list[tuple[Part, ...]] = []
        self.iterator: Iterator | None = None

    @property
    def zeros(self) -> tuple[Part, ...]:
        """ The zero part of each output. """
        return len(self.cod) * ((), )

    def part(self, n: int) -> tuple[Part, ...]:
        """ The homogeneous part of degree ``n``, read once and kept. """
        if self.degree is not None and n > self.degree:
            return self.zeros
        if self.iterator is None:
            self.iterator = self.series()
        while len(self.parts) <= n:
            parts = tuple(map(freeze, next(self.iterator, self.zeros)))
            if len(parts) != len(self.cod) or any(
                    len(m.exponent) != len(self.dom)
                    or m.degree != len(self.parts)
                    for part in parts for m, _ in part):
                raise ValueError(
                    f"Expected parts of degree {len(self.parts)} with an "
                    f"exponent for each of {self.dom} and a part for each "
                    f"of {self.cod}, got {parts}.")
            self.parts.append(parts)
        return self.parts[n]

    def truncate(self, n: int) -> Species:
        """ The finite species of the parts of degree at most ``n``. """
        return type(self).lazy(self.dom, self.cod, self.part, n)

    @classmethod
    def lazy(cls, dom: Ty, cod: Ty, part: Callable[[int], tuple],
             degree: int | None = None) -> Species:
        """ The species whose part of degree ``n`` is ``part(n)``. """
        degrees = count() if degree is None else range(degree + 1)
        return cls(dom, cod, lambda: map(part, degrees), degree)

    @classmethod
    def of(cls, dom: Ty, cod: Ty, *outputs: Mapping[Monomial, int]
           ) -> Species:
        """
        The finite species with the given sum of monomials for each output,
        each a mapping to multiplicities or an iterable of monomials.
        """
        if len(outputs) != len(cod):
            raise ValueError(f"Expected a sum for each of {cod}.")
        counters = [Counter(output) for output in outputs]
        degree = max((m.degree for c in counters for m in c), default=0)
        return cls.lazy(dom, cod, lambda n: tuple(
            {m: k for m, k in c.items() if m.degree == n}
            for c in counters), degree)

    @classmethod
    def rewire(cls, dom: Ty, cod: Ty, inputs: Sequence[int]) -> Species:
        """ The species whose output ``j`` is the input ``inputs[j]``. """
        return cls.of(dom, cod, *({Monomial(tuple(
            int(i == j) for i in range(len(dom)))): 1} for j in inputs))

    @classmethod
    def id(cls, dom: Ty | None = None) -> Species:
        """ Each output is its input. """
        dom = Ty() if dom is None else dom
        return cls.rewire(dom, dom, range(len(dom)))

    @classmethod
    def zero(cls, dom: Ty, cod: Ty) -> Species:
        """ The species with no structures. """
        return cls.of(dom, cod, *len(cod) * [{}])

    @classmethod
    def swap(cls, left: Ty, right: Ty) -> Species:
        """ The symmetry of the cartesian product. """
        n, m = len(left), len(right)
        return cls.rewire(
            left @ right, right @ left, [*range(n, n + m), *range(n)])

    @classmethod
    def copy(cls, x: Ty, n: int = 2) -> Species:
        """ The diagonal, each output of ``x ** n`` its input of ``x``. """
        return cls.rewire(x, Ty().tensor(*n * [x]), n * [*range(len(x))])

    @classmethod
    def plus(cls, x: Ty) -> Species:
        """ The sum ``x @ x -> x``, of each input and its copy. """
        n = len(x)
        return cls.of(x @ x, x, *({
            Monomial(tuple(int(j == i) for j in range(2 * n))): 1,
            Monomial(tuple(int(j == n + i) for j in range(2 * n))): 1}
            for i in range(n)))

    @classmethod
    def times(cls, x: Ty) -> Species:
        """ The product ``x @ x -> x``, of each input and its copy. """
        n = len(x)
        return cls.of(x @ x, x, *({Monomial(tuple(
            int(j in (i, n + i)) for j in range(2 * n))): 1}
            for i in range(n)))

    def __add__(self, other: Species) -> Species:
        assert_isinstance(other, Species)
        if (self.dom, self.cod) != (other.dom, other.cod):
            raise ValueError(f"Expected parallel species, got {self} and "
                             f"{other}.")
        degree = None if None in (self.degree, other.degree)\
            else max(self.degree, other.degree)
        return type(self).lazy(self.dom, self.cod, lambda n: tuple(
            Counter(dict(left)) + Counter(dict(right))
            for left, right in zip(self.part(n), other.part(n))), degree)

    def then(self, *others: Species) -> Species:
        """
        The substitution of ``self`` into ``other``, i.e. the structures of
        ``other`` whose labels are structures of ``self``.

        Raises:
            ValueError : When ``self`` has a constant term and ``other`` is
                infinite, whose parts would then be infinite sums.
        """
        result = self
        for other in others:
            result = result.substitute_into(other)
        return result

    def substitute_into(self, other: Species) -> Species:
        """ The substitution of ``self`` into ``other``, see :meth:`then`. """
        assert_isinstance(other, Species)
        assert_iscomposable(self, other)
        constant = any(self.part(0))
        if constant and other.degree is None:
            raise ValueError(NOT_GUARDED.format(self))
        degree = None if None in (self.degree, other.degree)\
            else other.degree * max(self.degree, 1)

        def part(n):
            top = other.degree if constant else n if other.degree is None\
                else min(n, other.degree)
            return tuple(sum((
                self.substitute_part(other.part(d)[j], n, int(not constant))
                for d in range(top + 1)), Counter())
                for j in range(len(other.cod)))
        return type(self).lazy(self.dom, other.cod, part, degree)

    def substitute_part(self, part: Part, n: int, lowest: int
                        ) -> Counter[Monomial]:
        """ The substitution of ``self`` into a sum of monomials. """
        result = Counter()
        for term, k in part:
            for m, j in self.substitute(term, n, lowest).items():
                result[m] += k * j
        return result

    def substitute(self, term: Monomial, n: int, lowest: int
                   ) -> Counter[Monomial]:
        """
        The part of degree ``n`` of the substitution of ``self`` into one
        monomial ``X^k/H``: one term for each way of choosing a term of
        ``self`` for each slot, up to ``H``, whose group is generated by the
        groups of the terms chosen, each on its block of labels, and by the
        permutations of ``H`` that keep the choice, moving whole blocks.
        """
        kinds, size = sorts(term.exponent), term.degree
        if size * lowest > n:
            return Counter()
        choices = {s: [(m, c) for d in range(lowest, n + 1)
                       for m, k in self.part(d)[s] for c in range(k)]
                   for s in set(kinds)}

        def assignments(i, budget):
            if i == size:
                if not budget:
                    yield ()
                return
            for m, c in choices[kinds[i]]:
                if m.degree + lowest * (size - i - 1) <= budget:
                    for rest in assignments(i + 1, budget - m.degree):
                        yield ((m, c), ) + rest

        seen, result = set(), Counter()
        for choice in assignments(0, n):
            if min(tuple(choice[inverse(h)[i]] for i in range(size))
                   for h in term.stabiliser) != choice:
                continue
            if choice in seen:
                continue
            seen.add(choice)
            result[self.compose(term, choice)] += 1
        return result

    def compose(self, term: Monomial, choice: Sequence[tuple[Monomial, int]]
                ) -> Monomial:
        """ The monomial of a choice of terms of ``self`` for each slot. """
        exponent = [sum(m.exponent[s] for m, _ in choice)
                    for s in range(len(self.dom))]
        cursor = list(offsets(exponent))
        blocks = [[0] * m.degree for m, _ in choice]
        for s in range(len(self.dom)):
            for block, (m, _) in zip(blocks, choice):
                start = offsets(m.exponent)[s]
                for t in range(m.exponent[s]):
                    block[start + t], cursor[s] = cursor[s], cursor[s] + 1
        size = sum(exponent)
        generators = [embed(h, block, size) for block, (m, _)
                      in zip(blocks, choice) for h in m.stabiliser]
        for h in term.stabiliser:
            if all(choice[h[i]] == choice[i] for i in range(len(choice))):
                move = list(range(size))
                for i, block in enumerate(blocks):
                    for t, slot in enumerate(block):
                        move[slot] = blocks[h[i]][t]
                generators.append(tuple(move))
        return Monomial(tuple(exponent), generators)

    def tensor(self, *others: Species) -> Species:
        """ The species side by side, each on its own inputs. """
        result = self
        for other in others:
            assert_isinstance(other, Species)
            result = result.beside(other)
        return result

    def beside(self, other: Species) -> Species:
        """ The tensor of two species, see :meth:`tensor`. """
        left, right = len(self.dom), len(other.dom)
        pad = lambda part, before, after: {
            Monomial(before * (0, ) + m.exponent + after * (0, ),
                     m.stabiliser): k for m, k in part}
        degree = None if None in (self.degree, other.degree)\
            else max(self.degree, other.degree)
        return type(self).lazy(
            self.dom @ other.dom, self.cod @ other.cod, lambda n: tuple(
                pad(part, 0, right) for part in self.part(n)) + tuple(
                pad(part, left, 0) for part in other.part(n)), degree)

    def derivative(self, i: int) -> Species:
        """
        The derivative in the input ``i``, i.e. the structures with one more
        label of ``i``, the one marked.

        >>> x = Ty("x")
        >>> cycles = Species.of(x, x, {Monomial((3, ), [(1, 2, 0)]): 1})
        >>> print(cycles.derivative(0))
        x**2
        """
        degree = None if self.degree is None else max(self.degree - 1, 0)
        return type(self).lazy(self.dom, self.cod, lambda n: tuple(Counter(
            d for m, k in part for _ in range(k) for d in m.derivative(i))
            for part in self.part(n + 1)), degree)

    @property
    def names(self) -> list[str]:
        """ The names of the inputs. """
        return [wire.name for wire in self.dom.inside]

    def count(self) -> tuple[Exponential, ...]:
        """
        The labelled count of each output, as an exponential generating
        series in the names of the inputs.

        Raises:
            ValueError : When two inputs have the same name.
        """
        names = self.names
        if len(set(names)) != len(names):
            raise ValueError(DUPLICATE_NAMES.format(self.dom))
        degrees = count() if self.degree is None else range(self.degree + 1)
        polynomial = lambda part: Polynomial[Natural]([
            (monomial(**dict(zip(names, m.exponent))), k * m.count())
            for m, k in part])
        return tuple(Exponential[Natural](lambda j=j: (
            polynomial(self.part(n)[j]) for n in degrees), self.degree)
            for j in range(len(self.cod)))

    def evaluate(self, *sets: Sequence, degree: int | None = None
                 ) -> tuple[frozenset, ...]:
        """
        The structures on the given sets of labels, one for each input, of
        degree at most ``degree``, each as its term, the copy of the term
        and the least tuple of labels in its orbit.

        Raises:
            ValueError : When the species is infinite and no degree is given.

        >>> x = Ty("x")
        >>> pairs = Species.of(x, x, {Monomial.symmetric(2): 1})
        >>> lists = Species.of(x, x, {Monomial((2, )): 1})
        >>> len(pairs.evaluate("abc")[0]), len(lists.evaluate("abc")[0])
        (6, 9)
        """
        if len(sets) != len(self.dom):
            raise ValueError(f"Expected a set for each of {self.dom}.")
        top = self.degree if degree is None else degree
        if top is None:
            raise ValueError(INFINITE)
        return tuple(frozenset(
            (m, c, orbit) for n in range(top + 1)
            for m, k in self.part(n)[j] for c in range(k)
            for orbit in m.orbits(sets)) for j in range(len(self.cod)))

    def __eq__(self, other):
        if self is other:
            return True
        if not isinstance(other, Species)\
                or None in (self.degree, other.degree):
            return NotImplemented
        n = max(self.degree, other.degree)
        return (self.dom, self.cod) == (other.dom, other.cod) and all(
            self.part(d) == other.part(d) for d in range(n + 1))

    __hash__ = None

    @classmethod
    def Equation(cls, *terms) -> AbstractEquation:
        """ An equation of species, up to their parts of degree DEGREE. """
        def key(term):
            return tuple(map(key, term)) if isinstance(term, tuple)\
                else (term.dom, term.cod, tuple(
                    map(term.part, range(cls.DEGREE + 1))))
        return AbstractEquation(*terms, up_to=key)

    def __repr__(self):
        if self.degree is None:
            return f"Species({self.dom!r}, {self.cod!r}, <{self}>)"
        outputs = ", ".join(repr({
            m: k for d in range(self.degree + 1) for m, k in self.part(d)[j]
        }) for j in range(len(self.cod)))
        return f"Species.of({self.dom!r}, {self.cod!r}, {outputs})"

    def __str__(self):
        top = self.REPR_DEGREE if self.degree is None else self.degree
        names = self.names
        outputs = [" + ".join([
            ("" if k == 1 else f"{k}*") + m.to_str(names)
            for n in range(top + 1) for m, k in self.part(n)[j]] + (
                ["..."] if self.degree is None else [])) or "0"
            for j in range(len(self.cod))]
        return outputs[0] if len(outputs) == 1 else f"({', '.join(outputs)})"

    @classmethod
    def strategy(cls, *, dom=None, cod=None, **_):
        """
        Generate finite species of at most two terms for each output, each of
        degree at most two, with a group generated by at most two
        permutations, between lists of at most two sorts.
        """
        from hypothesis import strategies as st

        types = st.lists(Ty.generator_strategy(), max_size=2).map(
            lambda xs: Ty().tensor(*xs))

        @st.composite
        def monomials(draw, inputs):
            exponent = tuple(draw(st.lists(
                st.integers(0, 2), min_size=inputs, max_size=inputs).filter(
                    lambda ks: sum(ks) <= 2)))
            relabelling = st.tuples(*(
                st.permutations(range(start, start + k))
                for start, k in zip(offsets(exponent), exponent))).map(
                    lambda parts: tuple(i for part in parts for i in part))
            return Monomial(exponent, draw(st.lists(relabelling, max_size=2)))

        @st.composite
        def species(draw):
            x = draw(types) if dom is None else dom
            y = draw(types) if cod is None else cod
            return cls.of(x, y, *(draw(st.lists(
                monomials(len(x)), max_size=2)) for _ in range(len(y))))
        return species()
