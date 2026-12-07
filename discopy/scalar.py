"""
Scalars, each with the strongest structure of :mod:`~discopy.abc` it
implements: a :class:`~discopy.abc.Rig` when its elements have no
negatives, a :class:`~discopy.abc.Ring` when they do.

A scalar wraps a Python value and takes its two operations from its class:
``+`` is the sum of the rig and ``*``, also written ``@`` and ``>>`` as in
any :class:`~discopy.abc.Monoid`, its product, with ``zero()`` and ``id()``
as their units.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Scalar
    Boolean
    Natural
    Tropical
    Viterbi
    Integer
    Real
    Complex
    Polynomial
    Series
    Exponential

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        monomial
        multiple
        degree
        product

Example
-------
The same polynomial evaluates in every rig, e.g. :math:`x \\times y + z`
counts in :class:`Natural`, decides in :class:`Boolean` and finds the
shortest path in :class:`Tropical`:

>>> poly = lambda x, y, z: x * y + z
>>> assert poly(*map(Natural, (2, 3, 4))) == Natural(10)
>>> assert poly(*map(Boolean, (True, False, True))) == Boolean(True)
>>> assert poly(*map(Tropical, (2, 3, 4))) == Tropical(4)
"""

from __future__ import annotations

import operator
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass
from itertools import count
from math import comb, inf, prod
from numbers import (
    Complex as ComplexNumber, Integral, Real as RealNumber)
from typing import Any, ClassVar, Self

from discopy.abc import Ring, Rig
from discopy.testable import Equation as AbstractEquation, TestableGeneric
from discopy.utils import assert_isinstance, classproperty, get_origin


@dataclass(frozen=True)
class Scalar(Rig):
    """
    A scalar of a rig whose operations are those of its class: ``add`` and
    ``mul`` on the values, with units ``zero_value`` and ``one_value``.

    Parameters:
        value : The Python value of the scalar.

    Example
    -------
    >>> class Max(Scalar):
    ...     add, mul = staticmethod(max), staticmethod(min)
    ...     zero_value, one_value = 0, 1
    >>> assert Max(.5) + Max(.2) == Max(.5) and Max(.5) * Max(.2) == Max(.2)
    """
    value: Any
    add: ClassVar[Callable] = staticmethod(operator.add)
    mul: ClassVar[Callable] = staticmethod(operator.mul)
    zero_value: ClassVar[Any] = 0
    one_value: ClassVar[Any] = 1
    values: ClassVar[tuple] = (0, 1, 2, 3)
    """ The values a law is checked on, exact under both operations. """

    def __post_init__(self):
        """ Check the value, which a subclass may restrict. """

    @classmethod
    def id(cls, dom=None) -> Self:
        """ The one of the rig, the unit of its product. """
        return cls(cls.one_value)

    @classmethod
    def zero(cls, dom=None, cod=None) -> Self:
        """ The zero of the rig, the unit of its sum. """
        return cls(cls.zero_value)

    def __add__(self, other: Self) -> Self:
        assert_isinstance(other, type(self))
        return type(self)(self.add(self.value, other.value))

    def __repr__(self):
        value = f"float({str(self.value)!r})" if self.value in (inf, -inf)\
            else repr(self.value)
        return f"{type(self).__name__}({value})"

    def tensor(self, *others: Self) -> Self:
        """ The product of a scalar with ``others``, also written ``*``. """
        result = self
        for other in others:
            assert_isinstance(other, type(self))
            result = type(self)(self.mul(result.value, other.value))
        return result

    __mul__ = tensor

    @classmethod
    def strategy(cls, **_):
        """ Generate the scalars of :attr:`values`. """
        from hypothesis import strategies as st

        return st.sampled_from(cls.values).map(cls)


class RingScalar(Scalar, Ring):
    """
    A scalar of a ring, whose negative is that of its value.

    >>> assert Integer(2) - Integer(3) == -Integer(1)
    """
    values: ClassVar[tuple] = (-2, -1, 0, 1, 2)

    def __neg__(self) -> Self:
        return type(self)(-self.value)


class Boolean(Scalar):
    """
    The booleans with ``or`` as sum and ``and`` as product, the rig of
    relations.

    >>> assert Boolean(True) + Boolean(False) == Boolean(True)
    >>> assert Boolean(True) * Boolean(False) == Boolean.zero()
    """
    add = staticmethod(operator.or_)
    mul = staticmethod(operator.and_)
    zero_value, one_value, values = False, True, (False, True)

    def __post_init__(self):
        if not isinstance(self.value, bool):
            raise ValueError(f"Expected a boolean, got {self.value!r}.")


class Natural(Scalar):
    """
    The natural numbers, the rig of counting.

    >>> assert Natural(2) * Natural(3) + Natural.id() == Natural(7)
    >>> Natural(-1)
    Traceback (most recent call last):
    ...
    ValueError: Expected a natural number, got -1.
    """
    def __post_init__(self):
        if operator.index(self.value) < 0:
            raise ValueError(f"Expected a natural number, got {self.value}.")


class Tropical(Scalar):
    """
    The tropical rig, with ``min`` as sum and ``+`` as product, whose zero is
    infinity and one is zero: the rig of shortest paths.

    >>> assert Tropical(2) + Tropical(3) == Tropical(2)
    >>> assert Tropical(2) * Tropical(3) == Tropical(5)
    >>> assert Tropical(2) + Tropical.zero() == Tropical(2)
    >>> Tropical.zero()
    Tropical(float('inf'))
    """
    add, mul = staticmethod(min), staticmethod(operator.add)
    zero_value, one_value, values = inf, 0, (inf, 0, 1, 2, 3)

    def __post_init__(self):
        if not self.value > -inf:
            raise ValueError(f"Expected a number or inf, got {self.value}.")


class Viterbi(Scalar):
    """
    The Viterbi rig of probabilities, with ``max`` as sum and ``*`` as
    product: the rig of most likely paths.

    >>> assert Viterbi(.5) + Viterbi(.25) == Viterbi(.5)
    >>> assert Viterbi(.5) * Viterbi(.5) == Viterbi(.25)
    """
    add = staticmethod(max)
    zero_value, one_value, values = 0., 1., (0., .25, .5, 1.)

    def __post_init__(self):
        if not 0 <= self.value <= 1:
            raise ValueError(f"Expected a probability, got {self.value}.")


class Integer(RingScalar):
    """
    The integers, the initial ring.

    >>> assert Integer(2) * -Integer(3) == Integer(-6)
    """
    def __post_init__(self):
        if not isinstance(self.value, Integral):
            raise ValueError(f"Expected an integer, got {self.value!r}.")


class Real(RingScalar):
    """
    The real numbers as floats, a ring up to rounding: its laws are checked
    on small integers, which floats hold exactly.

    >>> assert Real(.5) + Real(.5) == Real.id()
    """
    zero_value, one_value = 0., 1.
    values = (-2., -1., 0., .5, 1., 2.)

    def __post_init__(self):
        if not isinstance(self.value, RealNumber):
            raise ValueError(f"Expected a real number, got {self.value!r}.")


class Complex(RingScalar):
    """
    The complex numbers, a ring up to rounding like :class:`Real`.

    >>> assert Complex(1j) * Complex(1j) == -Complex.id()
    """
    zero_value, one_value = 0j, 1 + 0j
    values = (-1 + 0j, 0j, 1 + 0j, 1j, -1j, 1 + 1j)

    def __post_init__(self):
        if not isinstance(self.value, ComplexNumber):
            raise ValueError(
                f"Expected a complex number, got {self.value!r}.")


type Monomial = tuple[tuple[str, int], ...]
"""
A monomial in named variables, the sorted pairs of a variable and its positive
power, e.g. ``(("x", 2), ("y", 1))`` for :math:`x^2 y`, and ``()`` for one.
"""


def monomial(**powers: int) -> Monomial:
    """
    The monomial with the given powers, in normal form: sorted by variable,
    without the variables of power zero.

    >>> monomial(y=1, x=2, z=0)
    (('x', 2), ('y', 1))
    """
    return tuple(sorted((x, n) for x, n in powers.items() if n))


def multiple(n: int, x: Scalar) -> Scalar:
    """
    The sum of ``n`` copies of a scalar, which every rig has.

    >>> assert multiple(3, Natural(2)) == Natural(6)
    >>> assert multiple(3, Boolean(True)) == Boolean(True)
    >>> assert multiple(0, Tropical(2)) == Tropical.zero()
    """
    result = type(x).zero()
    for _ in range(n):
        result = result + x
    return result


@dataclass(frozen=True)
class Polynomial[dtype](Rig, TestableGeneric):
    """
    A polynomial in named variables with coefficients in a rig of scalars
    ``dtype``, kept as a sum of monomials in normal form: in graded
    lexicographic order, with no zero coefficient.

    Parameters:
        terms : A mapping or a sequence of pairs from :obj:`Monomial` to
            coefficients, given as scalars or as their values.

    Example
    -------
    >>> x, y = map(Polynomial[Natural].variable, "xy")
    >>> p = (x + y) ** 2
    >>> print(p)
    x**2 + 2*x*y + y**2
    >>> assert p(x=Natural(1), y=Natural(2)) == Natural(9)
    >>> assert p.substitute(y=x) == Polynomial[Natural].constant(4) * x * x
    >>> print(p.derivative("x"))
    2*x + 2*y

    The same polynomial decides in :class:`Boolean` and finds the shortest
    path in :class:`Tropical`:

    >>> q = Polynomial[Tropical]({monomial(x=1, y=1): 0, monomial(z=1): 0})
    >>> assert q(x=Tropical(2), y=Tropical(3), z=Tropical(7)) == Tropical(5)
    """
    terms: tuple[tuple[Monomial, Scalar], ...] = ()
    dtype: ClassVar[Any] = Natural

    @classmethod
    def checked_params(cls) -> tuple:
        """ The natural numbers, the integers and the booleans. """
        return (Natural, Integer, Boolean)

    def __post_init__(self):
        result: dict[Monomial, Scalar] = {}
        for key, value in (self.terms.items() if isinstance(
                self.terms, Mapping) else self.terms):
            value = value if isinstance(value, self.dtype)\
                else self.dtype(value)
            key = monomial(**dict(key))
            result[key] = result[key] + value if key in result else value
        object.__setattr__(self, "terms", tuple(sorted(
            ((key, value) for key, value in result.items()
             if value != self.dtype.zero()),
            key=lambda term: (degree(term[0]), [
                (x, -n) for x, n in term[0]]))))

    @classmethod
    def id(cls, dom=None) -> Self:
        """ The constant polynomial one. """
        return cls.constant(cls.dtype.id())

    @classmethod
    def zero(cls, dom=None, cod=None) -> Self:
        """ The zero polynomial, with no terms. """
        return cls()

    @classmethod
    def constant(cls, value) -> Self:
        """ The constant polynomial with the given coefficient. """
        return cls({(): value})

    @classmethod
    def variable(cls, name: str) -> Self:
        """ The polynomial of one variable to the power one. """
        return cls({((name, 1), ): cls.dtype.id()})

    @property
    def degree(self) -> int:
        """ The largest total degree of a monomial, zero for constants. """
        return max((degree(key) for key, _ in self.terms), default=0)

    @property
    def variables(self) -> tuple[str, ...]:
        """ The variables of the polynomial, sorted. """
        return tuple(sorted({x for key, _ in self.terms for x, _ in key}))

    def homogeneous(self, n: int) -> Self:
        """ The terms of total degree ``n``. """
        return type(self)(
            (key, value) for key, value in self.terms if degree(key) == n)

    def truncate(self, n: int) -> Self:
        """ The terms of total degree at most ``n``. """
        return type(self)(
            (key, value) for key, value in self.terms if degree(key) <= n)

    def __add__(self, other: Self) -> Self:
        assert_isinstance(other, type(self))
        return type(self)(self.terms + other.terms)

    def tensor(self, *others: Self) -> Self:
        """ The product of polynomials, also written ``*``. """
        result = self
        for other in others:
            assert_isinstance(other, type(self))
            result = type(self)([
                (product(key, other_key), value * other_value)
                for key, value in result.terms
                for other_key, other_value in other.terms])
        return result

    __mul__ = tensor

    def __pow__(self, n: int) -> Self:
        return type(self).id().tensor(*n * [self])

    def __call__(self, **values: Scalar) -> Scalar:
        """ The evaluation at a scalar for each variable. """
        return sum((value.tensor(*(
            values[x] for x, power in key for _ in range(power)))
            for key, value in self.terms), self.dtype.zero())

    def substitute(self, **others: Self) -> Self:
        """ The substitution of a polynomial for each of some variables. """
        return sum((type(self).constant(value).tensor(*(
            others.get(x, type(self).variable(x))
            for x, power in key for _ in range(power)))
            for key, value in self.terms), type(self).zero())

    def derivative(self, x: str) -> Self:
        """ The partial derivative in the variable ``x``. """
        return type(self)(
            (monomial(**dict(key) | {x: dict(key)[x] - 1}),
             multiple(dict(key)[x], value))
            for key, value in self.terms if x in dict(key))

    def series(self) -> Series:
        """ The polynomial as a finite :class:`Series`. """
        return Series[self.dtype].of(self)

    def __repr__(self):
        terms = {key: value.value for key, value in self.terms}
        return f"Polynomial[{self.dtype.__name__}]({terms!r})"

    def __str__(self):
        if not self.terms:
            return str(self.dtype.zero().value)
        return " + ".join("*".join(
            ([] if key and value == self.dtype.id() else [str(value.value)])
            + [x if n == 1 else f"{x}**{n}" for x, n in key])
            for key, value in self.terms)

    @classmethod
    def strategy(cls, **_):
        """ Generate polynomials of at most three terms in ``x`` and ``y``. """
        from hypothesis import strategies as st

        monomials = st.dictionaries(
            st.sampled_from("xy"), st.integers(1, 2), max_size=2).map(
                lambda powers: monomial(**powers))
        return st.lists(st.tuples(
            monomials, cls.dtype.strategy()), max_size=3).map(cls)


def degree(key: Monomial) -> int:
    """
    The total degree of a monomial.

    >>> degree(monomial(x=2, y=1))
    3
    """
    return sum(n for _, n in key)


def product(*keys: Monomial) -> Monomial:
    """
    The product of monomials, adding the powers of each variable.

    >>> product(monomial(x=1), monomial(x=1, y=1))
    (('x', 2), ('y', 1))
    """
    powers: dict[str, int] = {}
    for key in keys:
        for x, n in key:
            powers[x] = powers.get(x, 0) + n
    return monomial(**powers)


@dataclass(eq=False)
class Series[dtype](Rig, TestableGeneric):
    """
    A formal power series in named variables with coefficients in a rig of
    scalars ``dtype``, given by a generator of its homogeneous parts, the
    :class:`Polynomial` of each total degree in turn, which it reads once
    and keeps.

    Parameters:
        series : A function returning an iterator of homogeneous parts.
        degree : The degree past which every part is zero, ``None`` for a
            series not known to be a polynomial.

    Example
    -------
    >>> x = Polynomial[Natural].variable("x")
    >>> geometric = Series[Natural](lambda: (x ** n for n in count()))
    >>> print(geometric * geometric)
    1 + 2*x + 3*x**2 + 4*x**3 + ...
    >>> print(geometric.substitute(x=Series[Natural].of(x + x)))
    1 + 2*x + 4*x**2 + 8*x**3 + ...

    Equality of two infinite series is not decidable: they are equal only
    when they are one object, and the laws compare them up to the degree
    :attr:`DEGREE`, see :meth:`Equation`. Finite series compare exactly.

    >>> assert geometric != Series[Natural](lambda: (x ** n for n in count()))
    >>> assert (x * x).series() + x.series() == (x + x * x).series()
    """
    series: Callable[[], Iterator[Polynomial]]
    degree: int | None = None
    dtype: ClassVar[Any] = Natural
    DEGREE: ClassVar[int] = 5
    """ The degree up to which the laws compare series. """
    REPR_DEGREE: ClassVar[int] = 3
    """ The degree up to which the representation shows a series. """

    @classmethod
    def checked_params(cls) -> tuple:
        """ The natural numbers and the integers. """
        return (Natural, Integer)

    def __post_init__(self):
        self.parts: list[Polynomial] = []
        self.iterator: Iterator[Polynomial] | None = None

    @classproperty
    def polynomial(cls) -> type[Polynomial]:
        """ The polynomials the parts of the series are. """
        return Polynomial[cls.dtype]

    def part(self, n: int) -> Polynomial:
        """ The homogeneous part of degree ``n``, read once and kept. """
        if self.degree is not None and n > self.degree:
            return self.polynomial.zero()
        if self.iterator is None:
            self.iterator = self.series()
        while len(self.parts) <= n:
            self.parts.append(next(self.iterator, self.polynomial.zero()))
        return self.parts[n]

    def truncate(self, n: int) -> Polynomial:
        """ The sum of the parts of degree at most ``n``. """
        return sum(map(self.part, range(n + 1)), self.polynomial.zero())

    @classmethod
    def lazy(cls, truncation: Callable[[int], Polynomial],
             degree: int | None = None) -> Self:
        """
        The series whose part of degree ``n`` is that of ``truncation(n)``,
        a polynomial which agrees with the series up to degree ``n``.
        """
        degrees = count() if degree is None else range(degree + 1)
        return cls(lambda: (
            truncation(n).homogeneous(n) for n in degrees), degree)

    @classmethod
    def of(cls, polynomial: Polynomial) -> Self:
        """ A polynomial as a finite series. """
        return cls.lazy(lambda _: polynomial, polynomial.degree)

    @classmethod
    def id(cls, dom=None) -> Self:
        """ The constant series one. """
        return cls.of(cls.polynomial.id())

    @classmethod
    def zero(cls, dom=None, cod=None) -> Self:
        """ The zero series. """
        return cls.of(cls.polynomial.zero())

    @classmethod
    def variable(cls, name: str) -> Self:
        """ The series of one variable to the power one. """
        return cls.of(cls.polynomial.variable(name))

    @classmethod
    def multiply(cls, left: Polynomial, right: Polynomial, n: int
                 ) -> Polynomial:
        """ The product of the series, on truncations at degree ``n``. """
        return (left * right).truncate(n)

    @classmethod
    def power(cls, base: Polynomial, k: int, n: int) -> Polynomial:
        """ The power the substitution uses, on truncations at ``n``. """
        result = cls.polynomial.id()
        for _ in range(k):
            result = cls.multiply(result, base, n)
        return result

    @classmethod
    def differentiate(cls, polynomial: Polynomial, x: str) -> Polynomial:
        """ The derivative of a part of the series in ``x``. """
        return polynomial.derivative(x)

    def __add__(self, other: Self) -> Self:
        assert_isinstance(other, type(self))
        degrees = None if None in (self.degree, other.degree)\
            else max(self.degree, other.degree)
        return type(self).lazy(
            lambda n: self.truncate(n) + other.truncate(n), degrees)

    def tensor(self, *others: Self) -> Self:
        """ The product of series, also written ``*``. """
        result = self
        for other in others:
            assert_isinstance(other, type(self))
            result = result.times(other)
        return result

    __mul__ = tensor

    def times(self, other: Self) -> Self:
        """ The product of two series. """
        degrees = None if None in (self.degree, other.degree)\
            else self.degree + other.degree
        return type(self).lazy(lambda n: type(self).multiply(
            self.truncate(n), other.truncate(n), n), degrees)

    def substitute(self, **others: Self) -> Self:
        """
        The substitution of a series for each of some variables, which must
        have no constant term for each part to be a finite sum.

        Raises:
            ValueError : When a series substituted has a constant term.
        """
        for x, other in others.items():
            assert_isinstance(other, type(self))
            if other.part(0) != self.polynomial.zero():
                raise ValueError(NONZERO_CONSTANT.format(x, other))
        cls = type(self)
        degrees = [other.degree for other in others.values()]
        degrees = None if None in (self.degree, *degrees)\
            else self.degree * max(degrees + [1])

        def truncation(n):
            bases = {x: other.truncate(n) for x, other in others.items()}
            result = cls.polynomial.zero()
            for key, value in self.truncate(n).terms:
                term = cls.polynomial.constant(value)
                for x, k in key:
                    base = bases.get(x, cls.polynomial.variable(x))
                    term = cls.multiply(term, cls.power(base, k, n), n)
                result = result + term
            return result
        return cls.lazy(truncation, degrees)

    def derivative(self, x: str) -> Self:
        """ The partial derivative in the variable ``x``. """
        degrees = None if self.degree is None else max(self.degree - 1, 0)
        return type(self)(lambda: (type(self).differentiate(
            self.part(n + 1), x) for n in count()), degrees)

    def __eq__(self, other):
        if self is other:
            return True
        if type(self) is not type(other) or None in (
                self.degree, other.degree):
            return NotImplemented
        n = max(self.degree, other.degree)
        return self.truncate(n) == other.truncate(n)

    __hash__ = None

    @classmethod
    def Equation(cls, *terms) -> AbstractEquation:
        """ An equation of series, up to their truncation at DEGREE. """
        def truncate(term):
            return tuple(map(truncate, term)) if isinstance(term, tuple)\
                else term.truncate(cls.DEGREE)
        return AbstractEquation(*terms, up_to=truncate)

    def __repr__(self):
        name = f"{get_origin(type(self)).__name__}[{self.dtype.__name__}]"
        if self.degree is not None:
            return f"{name}.of({self.truncate(self.degree)!r})"
        return f"{name}({self})"

    def __str__(self):
        n = self.REPR_DEGREE if self.degree is None else self.degree
        parts = [str(self.part(k)) for k in range(n + 1)
                 if self.part(k) != self.polynomial.zero()]
        parts += ["..."] if self.degree is None else []
        return " + ".join(parts) or str(self.polynomial.zero())

    @classmethod
    def strategy(cls, **_):
        """
        Generate the series of a polynomial, times the series of every
        power of ``x`` or not.
        """
        from hypothesis import strategies as st

        x = cls.polynomial.variable("x")
        powers = cls(lambda: (x ** n for n in count()))
        return st.builds(
            lambda p, infinite: cls.of(p) * powers if infinite else cls.of(p),
            cls.polynomial.strategy(), st.booleans())


class Exponential[dtype](Series[dtype]):
    """
    An exponential generating series kept by its labelled counts: the
    coefficient of :math:`x^n` is :math:`n!` times that of the series, the
    number of structures on ``n`` labels, so that no division is needed and
    any rig of scalars counts. These are also called Hurwitz series.

    The product is the binomial convolution of the counts, i.e. the labels
    are split between the two factors, the power that substitution uses
    counts the sets of ``k`` structures, and the derivative shifts.

    Example
    -------
    There is one set on each finite set of labels, so there are :math:`2^n`
    pairs of sets and the Bell numbers of sets of non-empty sets:

    >>> x = Polynomial[Natural].variable("x")
    >>> sets = Exponential[Natural](lambda: (x ** n for n in count()))
    >>> nonempty = Exponential[Natural](
    ...     lambda: (x ** n if n else x.zero() for n in count()))
    >>> print(sets * sets)
    1 + 2*x + 4*x**2 + 8*x**3 + ...
    >>> print(sets.substitute(x=nonempty))
    1 + x + 2*x**2 + 5*x**3 + ...
    >>> assert sets.substitute(x=nonempty).part(5) == x.constant(52) * x ** 5
    >>> print(sets.derivative("x"))
    1 + x + x**2 + x**3 + ...
    """
    @classmethod
    def checked_params(cls) -> tuple:
        """ The natural numbers. """
        return (Natural, )

    @classmethod
    def multiply(cls, left: Polynomial, right: Polynomial, n: int
                 ) -> Polynomial:
        """ The binomial convolution of the counts, up to degree ``n``. """
        return cls.polynomial([
            (product(key, other_key), multiple(prod(
                comb(dict(key).get(x, 0) + k, k) for x, k in other_key),
                value * other_value))
            for key, value in left.terms for other_key, other_value
            in right.terms if degree(key) + degree(other_key) <= n])

    @classmethod
    def power(cls, base: Polynomial, k: int, n: int) -> Polynomial:
        """
        The count of the sets of ``k`` structures of ``base``, up to degree
        ``n``: the structure holding the first label of the first variable
        takes the rest of its labels, the others form a set of ``k - 1``.
        """
        if not k:
            return cls.polynomial.id()
        rest, terms = cls.power(base, k - 1, n), []
        for key, value in base.terms:
            for other_key, other_value in rest.terms:
                whole = dict(product(key, other_key))
                if sum(whole.values()) > n:
                    continue
                first, part = min(whole), dict(key)
                if first not in part:
                    continue
                ways = comb(whole[first] - 1, part[first] - 1) * prod(
                    comb(whole[x], part.get(x, 0))
                    for x in whole if x != first)
                terms.append((monomial(**whole), multiple(
                    ways, value * other_value)))
        return cls.polynomial(terms)

    @classmethod
    def differentiate(cls, polynomial: Polynomial, x: str) -> Polynomial:
        """ The shift of the counts, which takes one label of ``x``. """
        return cls.polynomial(
            (monomial(**dict(key) | {x: dict(key)[x] - 1}), value)
            for key, value in polynomial.terms if x in dict(key))


NONZERO_CONSTANT = "Cannot substitute for {} a series with a constant "\
    "term: {}."
