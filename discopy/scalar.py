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
from collections.abc import Callable
from dataclasses import dataclass
from math import inf
from numbers import (
    Complex as ComplexNumber, Integral, Real as RealNumber)
from typing import Any, ClassVar, Self

from discopy.abc import Ring, Rig
from discopy.utils import assert_isinstance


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
    def strategy(cls, dom=None, cod=None):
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
