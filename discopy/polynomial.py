"""
Polynomial functors and the datatypes they define.

A polynomial :math:`F(X) = \\bigoplus_i A_i \\otimes X^{\\otimes n_i}` is a
list of monomials, each a coefficient :math:`A_i`, a type without the
variable, and an exponent :math:`n_i \\in \\mathbb{N}`, the variable always
last. The sum :math:`\\oplus` of polynomials, written ``|``, concatenates
their monomials; their product, written ``@``, multiplies each monomial of
one with each of the other, gathering the variables last, which is why the
coefficients are read in a symmetric category; :meth:`Polynomial.compose`
substitutes a polynomial for the variable and :meth:`Polynomial.derivative`
gives the one-hole contexts.

A :class:`Datatype` is a polynomial with a carrier :math:`S` and a name for
each monomial: its constructors are the boxes
:math:`c_i : A_i \\otimes S^{\\otimes n_i} \\to S` and its terms the diagrams
they build by composition and tensor alone, i.e. the free monad of the
polynomial. An :class:`Algebra` is a functor out of them: the fold of a term
is its image.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Monomial
    Polynomial
    Datatype
    Algebra

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        chain

Example
-------
The lists of :math:`A` are the datatype of :math:`1 \\oplus A \\otimes X`:

>>> A, S = Ty('A'), Ty('S')
>>> L = Datatype.list(A, S)
>>> assert L.polynomial == Polynomial.unit() | Polynomial.variable(A)
>>> print(L.term(chain(2)))
A @ A @ Nil >> A @ Cons >> Cons
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Any

from discopy import monoidal
from discopy.monoidal import Box, Diagram, Ty
from discopy.utils import assert_isinstance


@dataclass(frozen=True)
class Monomial:
    """
    A coefficient :math:`A` times a power :math:`X^{\\otimes n}` of the
    variable.

    Parameters:
        coefficient : The type :math:`A`.
        exponent : The number :math:`n` of variables.

    >>> m = Monomial(Ty('A'), 2)
    >>> print(m, "|", m.at(Ty('S')))
    A @ X ** 2 | A @ S @ S
    """
    coefficient: Ty
    exponent: int = 0

    def __post_init__(self):
        assert_isinstance(self.coefficient, Ty)
        if self.exponent < 0:
            raise ValueError(f"Expected an exponent, got {self.exponent}.")

    def at(self, x: Ty) -> Ty:
        """ The type :math:`A \\otimes x^{\\otimes n}`. """
        return self.coefficient @ x ** self.exponent

    def __str__(self):
        power = "X" if self.exponent == 1 else f"X ** {self.exponent}"
        if not self.exponent:
            return str(self.coefficient)
        return power if not self.coefficient\
            else f"{self.coefficient} @ {power}"


@dataclass(frozen=True)
class Polynomial:
    """
    A sum of monomials, in order: the polynomials of a symmetric category
    with the sum ``|`` and the product ``@``. Equality is on the nose, the
    order of the monomials included.

    Parameters:
        monomials : The monomials, in order.

    Example
    -------
    >>> A, B = Ty('A'), Ty('B')
    >>> F = Polynomial.unit() | Polynomial.variable(A)
    >>> G = Polynomial.constant(B) | Polynomial.variable() ** 2
    >>> print(F @ G)
    B | X ** 2 | A @ B @ X | A @ X ** 3
    >>> print(F.compose(G))
    Ty() | A @ B | A @ X ** 2
    >>> print(G.derivative())
    X | X
    """
    monomials: tuple[Monomial, ...] = ()

    def __init__(self, *monomials: Monomial):
        for monomial in monomials:
            assert_isinstance(monomial, Monomial)
        object.__setattr__(self, "monomials", tuple(monomials))

    @classmethod
    def constant(cls, coefficient: Ty) -> Polynomial:
        """ The constant polynomial :math:`A`. """
        return cls(Monomial(coefficient, 0))

    @classmethod
    def unit(cls) -> Polynomial:
        """ The constant :math:`1`, the unit of the product. """
        return cls.constant(Ty())

    @classmethod
    def variable(cls, coefficient: Ty = Ty()) -> Polynomial:
        """ The monomial :math:`A \\otimes X`, the variable by default. """
        return cls(Monomial(coefficient, 1))

    def oplus(self, *others: Polynomial) -> Polynomial:
        """ The sum of polynomials, also written ``|``. """
        return type(self)(*self.monomials, *(
            m for other in others for m in other.monomials))

    __or__ = oplus

    def tensor(self, *others: Polynomial) -> Polynomial:
        """
        The product of polynomials, also written ``@``: the products of a
        monomial of each in order, its coefficients first, its variables
        last. With no ``others`` it is ``self``.
        """
        return reduce(lambda f, g: type(self)(*(
            Monomial(m.coefficient @ n.coefficient, m.exponent + n.exponent)
            for m in f.monomials for n in g.monomials)), others, self)

    __matmul__ = tensor

    def __pow__(self, n: int) -> Polynomial:
        if n < 0:
            raise ValueError(f"Expected an exponent, got {n}.")
        return type(self).unit().tensor(*n * [self])

    def compose(self, other: Polynomial) -> Polynomial:
        """
        The substitution of ``other`` for the variable:
        :math:`F(G) = \\bigoplus_i A_i \\otimes G^{\\otimes n_i}`.

        >>> X, A = Polynomial.variable(), Ty('A')
        >>> assert X.compose(X | X) == X | X
        >>> assert Polynomial.constant(A).compose(X) == Polynomial.constant(A)
        """
        return type(self)().oplus(*(
            type(self).constant(m.coefficient) @ other ** m.exponent
            for m in self.monomials))

    def derivative(self) -> Polynomial:
        """
        The one-hole contexts :math:`\\partial F = \\bigoplus_i n_i\\,A_i
        \\otimes X^{\\otimes n_i - 1}`: a monomial for each variable of each
        monomial, the hole in its place.
        """
        return type(self)(*(
            Monomial(m.coefficient, m.exponent - 1)
            for m in self.monomials for _ in range(m.exponent)))

    def at(self, x: Ty) -> tuple[Ty, ...]:
        """
        The summands :math:`A_i \\otimes x^{\\otimes n_i}` at a type, one for
        each monomial: a sum of types is not a type.

        >>> F = Polynomial.unit() | Polynomial.variable(Ty('A'))
        >>> F.at(Ty('S'))
        (monoidal.Ty(), monoidal.Ty(monoidal.Wire('A'), monoidal.Wire('S')))
        """
        return tuple(m.at(x) for m in self.monomials)

    def __repr__(self):
        return f"Polynomial({', '.join(map(repr, self.monomials))})"

    def __str__(self):
        return " | ".join(map(str, self.monomials)) or "Polynomial()"


class Datatype:
    """
    A polynomial with a carrier and a constructor for each monomial, a box
    :math:`A_i \\otimes S^{\\otimes n_i} \\to S` of the given name.

    Parameters:
        polynomial : The polynomial.
        carrier : The atomic type :math:`S` of the terms, which no
            coefficient may contain: a carrier wire is a hole.
        names : One distinct name for each monomial.

    Example
    -------
    >>> A, S = Ty('A'), Ty('S')
    >>> T = Datatype.tree(A, S)
    >>> leaf, node = T.constructors
    >>> assert T.term(("Node", ("Leaf", ), ("Leaf", ))) == leaf @ leaf >> node
    >>> T.term(("Node", ("Leaf", )))
    Traceback (most recent call last):
    ...
    ValueError: Node expects 2 children, got 1.
    """
    def __init__(self, polynomial: Polynomial, carrier: Ty, *names: str):
        assert_isinstance(polynomial, Polynomial)
        if not carrier.is_atomic:
            raise ValueError(f"The carrier {carrier} is not atomic.")
        if any(carrier.inside[0] in m.coefficient.inside
               for m in polynomial.monomials):
            raise ValueError(f"The carrier {carrier} is in a coefficient "
                             f"of {polynomial}.")
        if len(names) != len(polynomial.monomials)\
                or len(set(names)) < len(names):
            raise ValueError(f"Expected one distinct name per monomial of "
                             f"{polynomial}, got {names}.")
        self.polynomial, self.carrier = polynomial, carrier
        self.constructors = tuple(
            Box(name, m.at(carrier), carrier)
            for name, m in zip(names, polynomial.monomials))

    @classmethod
    def list(cls, data: Ty, carrier: Ty) -> Datatype:
        """ The lists of :math:`1 \\oplus A \\otimes X`: ``Nil``, ``Cons``. """
        return cls(Polynomial.unit() | Polynomial.variable(data),
                   carrier, "Nil", "Cons")

    @classmethod
    def tree(cls, data: Ty, carrier: Ty) -> Datatype:
        """ The binary trees of :math:`A \\oplus X^2`: ``Leaf``, ``Node``. """
        return cls(Polynomial.constant(data) | Polynomial.variable() ** 2,
                   carrier, "Leaf", "Node")

    def arity(self, box: Box) -> int:
        """ The number :math:`n_i` of children of a constructor. """
        return self.polynomial.monomials[self.constructors.index(box)].exponent

    def constructor(self, name: str) -> Box:
        """ The constructor of a given name. """
        for box in self.constructors:
            if box.name == name:
                return box
        raise ValueError(f"Unknown constructor {name!r}.")

    def term(self, value: tuple) -> Diagram:
        """
        The diagram of a term ``(name, *children)``: the coefficients of a
        node, then its children from left to right, then its constructor.

        Parameters:
            value : A nested tuple, the constructor name and its subterms.
        """
        if not isinstance(value, tuple) or not value:
            raise ValueError(f"Expected (name, *children), got {value!r}.")
        box, children = self.constructor(value[0]), value[1:]
        if len(children) != self.arity(box):
            raise ValueError(f"{box.name} expects {self.arity(box)} "
                             f"children, got {len(children)}.")
        coefficient = box.dom[:len(box.dom) - self.arity(box)]
        return Diagram.id(coefficient).tensor(
            *map(self.term, children)) >> box

    def substitute(self, term: Diagram, *children: Diagram) -> Diagram:
        """
        The multiplication of the free monad: a term with holes, i.e. with
        the carrier in its domain, with a diagram plugged into each hole.

        >>> A, S = Ty('A'), Ty('S')
        >>> L = Datatype.list(A, S)
        >>> nil, cons = L.constructors
        >>> assert L.substitute(cons, nil) == L.term(chain(1))
        """
        holes = [i for i in range(len(term.dom))
                 if term.dom[i:i + 1] == self.carrier]
        if len(holes) != len(children):
            raise ValueError(f"Expected {len(holes)} children for the holes "
                             f"of {term.dom}, got {len(children)}.")
        queue = iter(children)
        parts = [next(queue) if i in holes else Diagram.id(term.dom[i:i + 1])
                 for i in range(len(term.dom))]
        return Diagram.id(Ty()).tensor(*parts) >> term


def chain(n: int) -> tuple:
    """
    The term of a list of ``n`` elements, for :meth:`Datatype.list`.

    >>> chain(2)
    ('Cons', ('Cons', ('Nil',)))
    """
    if n < 0:
        raise ValueError(f"Expected a length, got {n}.")
    return reduce(lambda term, _: ("Cons", term), range(n), ("Nil", ))


@dataclass
class Algebra:
    """
    An algebra of a datatype: an image for each constructor in a category
    ``cod``, i.e. the functor out of the free monoidal category on the
    constructors that sends a term to its fold.

    Parameters:
        datatype : The datatype.
        ar_map : The image of each constructor.
        ob_map : The image of the carrier and of the atoms of the
            coefficients.
        cod : The codomain category.

    Example
    -------
    >>> from discopy import python
    >>> A, S, Int = Ty('A'), Ty('S'), python.Ty(int)
    >>> L = Datatype.list(A, S)
    >>> nil, cons = L.constructors
    >>> length = Algebra(L, {
    ...     nil: python.Function(lambda: 0, (), Int),
    ...     cons: python.Function(lambda a, n: n + 1, Int @ Int, Int)},
    ...     {A: Int, S: Int}, python.Function)
    >>> assert length(L.term(chain(3)))(7, 8, 9) == 3
    """
    datatype: Datatype
    ar_map: dict
    ob_map: dict
    cod: type

    def __post_init__(self):
        for box in self.datatype.constructors:
            if box not in self.ar_map:
                raise ValueError(f"No image for the constructor {box.name}.")

    @property
    def functor(self) -> monoidal.Functor:
        """ The functor from the free category on the constructors. """
        return monoidal.Functor(self.ob_map, self.ar_map, cod=self.cod)

    def __call__(self, term: Diagram) -> Any:
        """ The fold of a term, its image under :attr:`functor`. """
        return self.functor(term)
