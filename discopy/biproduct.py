# -*- coding: utf-8 -*-

"""
The free biproduct category, i.e. a symmetric category whose tensor is both a
product and a coproduct, see :cite:t:`Selinger10` §6.3: a Markov and a
comarkov category where copy, discard, merge and noise are natural.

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
    Matrix
    Swap
    Permutation
    Copy
    Discard
    Merge
    Noise
    Sum
    Functor
    Paths
    Equation
    TermBase
    Variable
    Constant
    Application
    Kappa
    Let

Plumbing
--------

The plumbing of a biproduct diagram is a :class:`Matrix` of natural numbers:
entry ``(i, j)`` counts the paths from input ``i`` to output ``j``. It is
copies, then a permutation, then merges, so that a
:class:`~discopy.markov.Cofunction` is a matrix with one ``1`` in each
column and a :class:`~discopy.comarkov.Function` one with one ``1`` in each
row. Composing plumbing multiplies its matrices, which
:meth:`~discopy.monoidal.Diagram.foliation` does: a merge then a copy is the
matrix of ones, the bialgebra law.

>>> x = Ty('x')
>>> copy, merge = Copy(x), Merge(x)
>>> assert (merge >> copy).foliation() == Matrix(
...     x @ x, x @ x, [[1, 1], [1, 1]])
>>> assert (copy >> merge).foliation() == Matrix(x, x, [[2]])

Axioms
------

Every box is natural for copy, discard, merge and noise, so that a box with
no input is noise and one with no output a discard: the unit is a zero
object.

>>> f = Box('f', x, x)
>>> assert Equation(f >> copy, copy >> f @ f)
>>> assert Equation(merge >> f, f @ f >> merge)
>>> assert Equation(Box('s', Ty(), x), Noise(x))
>>> bialgebra = Equation(merge >> copy,
...     copy @ copy >> x @ Swap(x, x) @ x >> merge @ merge)
>>> assert bialgebra
>>> bialgebra.draw(doctest="docs/_static/biproduct/bialgebra.svg")

.. image:: /_static/biproduct/bialgebra.svg
    :align: center

Note
----
An :class:`Equation` compares the :class:`Paths` of its diagrams, the
normal form of :cite:t:`Selinger10`'s Theorem 6.3: a box ``f`` is the
matrix of its components, from each of its inputs to each of its outputs,
and a diagram the matrix of the formal sums of the paths of components from
each input to each output.
"""

from __future__ import annotations

from collections import Counter
from operator import index
from typing import ClassVar

from discopy import comarkov, markov, matrix, messages, monoidal, symmetric
from discopy.abc import (
    BiproductCategory, ComarkovCategory, DaggerCategory,
    DaggerMonoidalCategory, MarkovCategory)
from discopy.cat import factory, kappa_calculus
from discopy.testable import FUEL
from discopy.monoidal import (  # noqa: F401  pylint: disable=unused-import
    Wire)
from discopy.python import finset
from discopy.utils import (
    AxiomError, BinaryBoxConstructor, assert_isatomic, assert_iscomposable,
    factory_key, factory_name, from_tree)


@factory
class Ty(markov.Ty, comarkov.Ty):
    """
    A biproduct type: applied to a function, a term of this module.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> term = x(lambda a: Constant(f)(a))
    >>> assert isinstance(term, Kappa) and term.eval() == f
    """


@factory
class Nat(markov.Nat, comarkov.Nat, Ty):
    """
    A natural number ``n`` seen as a biproduct type of length ``n``.

    Example
    -------
    >>> assert Nat(1) @ Nat(2) == Nat(3) and isinstance(Nat(3), Ty)
    """


Ty.nat_factory = Nat


class Layer(markov.Layer, comarkov.Layer):
    """
    A tensor product of generators and non-empty plumbing, where plumbing is
    a type when it is the identity and a :class:`Matrix` otherwise.

    Parameters:
        inside : Generators and plumbing, with at least one generator or one
                 matrix other than the identity.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> f = Box('f', x, y)
    >>> assert Layer(Copy(x), y, f, Merge(y)).boxes_or_types == (
    ...     Matrix(x @ y, x @ x @ y, [[1, 1, 0], [0, 0, 1]]), f, Merge(y))
    """


class _BoxKey:
    """ Hashable key wrapping a box whose ``data`` is unhashable. """
    __slots__ = ("box", )

    def __init__(self, box):
        self.box = box

    def __eq__(self, other):
        return self.box == (other.box if isinstance(other, _BoxKey) else other)

    def __hash__(self):
        return hash((
            factory_key(type(self.box)), self.box.name, self.box.dom,
            self.box.cod, self.box.is_dagger, self.box.method))

    def dagger(self):
        """ The key of the daggered box, for :meth:`Paths.conjugate`. """
        return _box_key(self.box.dagger())

    def __repr__(self):
        return repr(self.box)


def _box_key(box):
    try:
        hash(box)
    except TypeError:
        return _BoxKey(box)
    return box


class Paths(Counter):
    """
    A formal sum of paths, i.e. a multiset of tuples of components
    ``(box, i, j)`` from input ``i`` to output ``j`` of a box: the entries of
    the normal form of a biproduct diagram, see :meth:`Diagram.to_paths`.
    They form a semiring: the sum of formal sums is their union, the product
    the concatenation of each of their paths, and a natural number ``n`` is
    ``n`` times the path of length zero, so that a
    :class:`~discopy.matrix.Matrix` of paths has the identity and the
    plumbing of a matrix of natural numbers.

    Example
    -------
    >>> x = Ty('x')
    >>> f, g = Box('f', x, x), Box('g', x, x)
    >>> F, G = Paths({((f, 0, 0), ): 1}), Paths({((g, 0, 0), ): 2})
    >>> assert F * G == Paths({((f, 0, 0), (g, 0, 0)): 2})
    >>> assert F + G == Paths({((f, 0, 0), ): 1, ((g, 0, 0), ): 2})
    >>> assert 2 * F + 0 == F + F and Paths() == 0 and Paths({(): 1}) == 1
    """
    __hash__ = None

    @classmethod
    def cast(cls, other) -> Paths:
        """
        A formal sum of paths, ``n`` times the empty path for ``n``.

        >>> assert Paths.cast(2) == Paths({(): 2}) and Paths.cast(0) == Paths()
        """
        if isinstance(other, cls):
            return other
        if isinstance(other, bool):
            raise TypeError(messages.TYPE_ERROR.format("Paths or int", other))
        n = index(other)
        if n < 0:
            raise ValueError(messages.NEGATIVE_PATHS.format(n))
        return cls({(): n} if n else {})

    def __eq__(self, other):
        try:
            other = Paths.cast(other)
        except (TypeError, ValueError):
            return NotImplemented
        return Counter.__eq__(self, other)

    def __add__(self, other):
        try:
            other = Paths.cast(other)
        except TypeError:
            return NotImplemented
        return Paths(Counter.__add__(self, other))

    __radd__ = __add__

    def __mul__(self, other):
        try:
            other = Paths.cast(other)
        except TypeError:
            return NotImplemented
        result = Paths()
        for path, m in self.items():
            for other_path, n in other.items():
                result[path + other_path] += m * n
        return result

    def __rmul__(self, other):
        try:
            other = Paths.cast(other)
        except TypeError:
            return NotImplemented
        return other * self

    def conjugate(self) -> Paths:
        """
        The dagger of each path, its components daggered in reverse order,
        which :meth:`~discopy.matrix.Matrix.dagger` takes entrywise.

        >>> x = Ty('x')
        >>> f, g = Box('f', x, x @ x), Box('g', x, x)
        >>> assert Paths({((f, 0, 1), (g, 0, 0)): 2}).conjugate() == Paths(
        ...     {((g.dagger(), 0, 0), (f.dagger(), 1, 0)): 2})
        """
        return Paths({
            tuple((box.dagger(), j, i) for box, i, j in path[::-1]): n
            for path, n in self.items()})


@factory
class Diagram(markov.Diagram, comarkov.Diagram, BiproductCategory):
    """
    A biproduct diagram is a Markov and a comarkov diagram, whose plumbing is
    a :class:`Matrix` of natural numbers.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (monoidal.Ty) : The domain of the diagram, i.e. its input.
        cod (monoidal.Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    The sum of two boxes is a copy, the two boxes side by side, then a merge:

    >>> x = Ty('x')
    >>> f, g = Box('f', x, x), Box('g', x, x)
    >>> assert Equation(f + g, Copy(x) >> f @ g >> Merge(x))
    """
    ob = Ty
    matrix_factory: ClassVar[type["Matrix"]]
    cofunction_factory: ClassVar[type["Matrix"]]
    function_factory: ClassVar[type["Matrix"]]
    copy_factory: ClassVar[type["Copy"]]
    discard_factory: ClassVar[type["Discard"]]
    merge_factory: ClassVar[type["Merge"]]
    noise_factory: ClassVar[type["Noise"]]
    layer_factory = Layer

    dagger_involution = DaggerCategory.dagger_involution
    dagger_contravariance = DaggerCategory.dagger_contravariance
    dagger_monoidality = DaggerMonoidalCategory.dagger_monoidality
    str_transparency = monoidal.Diagram.str_transparency
    hypergraph_section = monoidal.Diagram.hypergraph_section.failing(
        messages.SCALAR_SPIDER)

    @classmethod
    def quotient_strategy(cls, *, dom=None, cod=None, fuel=FUEL):
        """
        Sample biproduct diagrams through their normal form: a matrix of
        paths into at most ``fuel + 1`` boxes side by side, then a matrix of
        paths out of them, with at most two paths between any two wires.
        """
        from hypothesis import strategies as st

        def paths(dom, cod):
            return st.tuples(*(st.tuples(*(
                st.integers(0, 2) if dom[i:i + 1] == cod[j:j + 1]
                else st.just(0) for j in range(len(cod))))
                for i in range(len(dom))))

        @st.composite
        def diagrams(draw):
            source = draw(cls.ob.strategy()) if dom is None else dom
            target = draw(cls.ob.strategy()) if cod is None else cod
            boxes = draw(st.lists(
                cls.generator_strategy(), max_size=fuel + 1))
            middle = cls.id().tensor(*boxes)
            return cls.from_matrix(
                draw(paths(source, middle.dom)), source, middle.dom)\
                >> middle >> cls.from_matrix(
                    draw(paths(middle.cod, target)), middle.cod, target)
        return diagrams()

    @classmethod
    def spider_factory(cls, n_legs_in, n_legs_out, typ, phase=None):
        """
        The merge of ``n_legs_in`` copies of an atomic type then its copy
        into ``n_legs_out``, i.e. the matrix of ones, which is how a
        hypergraph reads the spiders it fuses copies and merges into.

        >>> x = Ty('x')
        >>> assert Diagram.spider_factory(0, 1, x) == Noise(x)
        >>> assert Diagram.spider_factory(2, 2, x) == Matrix(
        ...     x @ x, x @ x, [[1, 1], [1, 1]])
        """
        if phase is not None:
            raise ValueError(messages.NO_SUCH_SPIDER.format(
                factory_name(cls), "copies and merges"))
        return cls.from_matrix(
            [[1] * n_legs_out] * n_legs_in, typ ** n_legs_in,
            typ ** n_legs_out)

    @classmethod
    def equation_factory(cls, *terms: Diagram) -> Equation:
        """
        The equation of a law, compared by the :class:`Paths` of its terms.

        >>> x = Ty('x')
        >>> f = Box('f', x, x)
        >>> assert Diagram.equation_factory(f >> Discard(x), Discard(x))
        """
        return Equation(*terms)

    @classmethod
    def from_matrix(cls, array, dom: monoidal.Ty, cod: monoidal.Ty
                    ) -> Diagram:
        """
        A native :class:`Matrix` box when the category has a matching matrix
        factory, its factorisation by
        :meth:`~discopy.abc.BiproductCategory.matrix` otherwise.

        Parameters:
            array : The number of paths from each input to each output.
            dom : The domain, i.e. the wires to copy.
            cod : The codomain, i.e. the wires to merge into.

        Example
        -------
        >>> x = Ty('x')
        >>> assert Diagram.from_matrix([[1, 1]], x, x @ x) == Copy(x)
        """
        if cls.matrix_factory.ar is cls:
            return cls.matrix_factory(dom, cod, array)
        return super().from_matrix(array, dom, cod)

    @classmethod
    def from_cofunction(cls, cofunc, dom: monoidal.Ty) -> Diagram:
        """
        The matrix of a cofunction, with one path into each output.

        >>> x, y = Ty('x'), Ty('y')
        >>> f = Diagram.from_cofunction([1, 0, 0], x @ y)
        >>> assert f == Matrix(x @ y, y @ x @ x, [[0, 1, 1], [1, 0, 0]])
        >>> Diagram.from_cofunction([-1], x @ y)
        Traceback (most recent call last):
            ...
        ValueError: Expected indices below 2, got [-1] instead.
        """
        cofunc = [index(i) for i in cofunc]
        if any(not 0 <= i < len(dom) for i in cofunc):
            raise ValueError(messages.OUT_OF_RANGE.format(len(dom), cofunc))
        cod = dom[:0].tensor(*(dom[i] for i in cofunc))
        return cls.from_matrix([[int(i == k) for k in cofunc]
                                for i in range(len(dom))], dom, cod)

    @classmethod
    def from_function(cls, func, cod: monoidal.Ty) -> Diagram:
        """
        The matrix of a function, with one path out of each input.

        >>> x, y = Ty('x'), Ty('y')
        >>> f = Diagram.from_function([1, 0, 0], x @ y)
        >>> assert f == Matrix(y @ x @ x, x @ y, [[0, 1], [1, 0], [1, 0]])
        """
        func = [index(j) for j in func]
        if any(not 0 <= j < len(cod) for j in func):
            raise ValueError(messages.OUT_OF_RANGE.format(len(cod), func))
        dom = cod[:0].tensor(*(cod[j] for j in func))
        return cls.from_matrix([[int(j == k) for j in range(len(cod))]
                                for k in func], dom, cod)

    def to_paths(self) -> tuple:
        """
        The normal form of a biproduct diagram: its domain, its codomain and
        its image under the :class:`Functor` into the
        :class:`~discopy.matrix.Matrix` of :class:`Paths` sending each box to
        the paths of length one from each of its inputs to each of its
        outputs, which two diagrams share if and only if they are equal in
        every biproduct category, see :cite:t:`Selinger10` Theorem 6.3.

        >>> x = Ty('x')
        >>> f = Box('f', x, x)
        >>> _, _, paths = (Copy(x) >> f @ f >> Merge(x)).to_paths()
        >>> assert paths == matrix.Matrix[Paths](
        ...     [Paths({((f, 0, 0), ): 2})], 1, 1)
        """
        cod = matrix.Matrix[Paths]
        with matrix.backend("numpy"):
            result = Functor(len, lambda box: cod(
                [Paths({((_box_key(box), i, j), ): 1})
                 for i in range(len(box.dom)) for j in range(len(box.cod))],
                len(box.dom), len(box.cod)), cod=cod)(self)
            return self.dom, self.cod, result.map(Paths.cast, dtype=Paths)


class Box(markov.Box, comarkov.Box, Diagram):
    """
    A biproduct box is a Markov and a comarkov box in a biproduct diagram,
    natural for copy, discard, merge and noise whatever flags it declares.

    Parameters:
        name (str) : The name of the box.
        dom (monoidal.Ty) : The domain of the box, i.e. its input.
        cod (monoidal.Ty) : The codomain of the box, i.e. its output.

    Example
    -------
    >>> x = Ty('x')
    >>> f = Box('f', x, x, is_deterministic=False)
    >>> assert Equation(f >> Copy(x), Copy(x) >> f @ f)
    """


class Matrix(Box):
    """
    A matrix of natural numbers as plumbing: ``array[i][j]`` is the number of
    paths from input ``i`` to output ``j``, which needs ``dom[i] == cod[j]``
    when it is not zero. It holds a :class:`~discopy.matrix.Matrix` of
    integers, an arrow of the free biproduct category on one object.
    Composing and tensoring plumbing is composing and tensoring its matrices,
    and its dagger is the transpose.

    A :class:`Layer` stores it as plumbing rather than as a generator. A
    permutation matrix constructs a :class:`Permutation`, a row of ones on
    one wire a :class:`Copy` and a column of ones a :class:`Merge`.

    Parameters:
        dom : The domain, i.e. the wires to copy.
        cod : The codomain, i.e. the wires to merge into.
        array : The number of paths from each input to each output.

    Examples
    --------
    >>> x, y = Ty('x'), Ty('y')
    >>> f = Matrix(x @ y, x @ y @ x, [[2, 0, 1], [0, 1, 0]])
    >>> assert f.array == matrix.Matrix[int]([[2, 0, 1], [0, 1, 0]], 2, 3)
    >>> assert Matrix(x, x @ x, [[1, 1]]) == Copy(x)
    >>> assert Matrix(x @ y, y @ x, [[0, 1], [1, 0]]) == Swap(x, y)
    >>> assert f.dagger() == Matrix(x @ y @ x, x @ y, [[2, 0], [0, 1], [1, 0]])
    >>> assert Copy(x) @ Merge(y) == Matrix(
    ...     x @ y @ y, x @ x @ y, [[1, 1, 0], [0, 0, 1], [0, 0, 1]])
    >>> f.draw(doctest='docs/_static/biproduct/matrix.svg')

    .. image:: /_static/biproduct/matrix.svg
        :align: center
    """
    serialised_attrs = ("dom", "cod", "array")

    def __new__(cls, dom: monoidal.Ty | None = None,
                cod: monoidal.Ty | None = None, array=None):
        if dom is None or cod is None or cls is not cls.ar.matrix_factory:
            return super().__new__(cls)
        rows = cls.check(dom, cod, array)
        columns = [[row[j] for row in rows] for j in range(len(cod))]
        if all(sorted(line) == [0] * (len(line) - 1) + [1]
               for line in rows + columns):
            return cls.ar.from_permutation(
                [column.index(1) for column in columns], dom)
        if len(dom) == 1 and rows == [[1] * len(cod)]:
            return cls.ar.copy_factory(dom, len(cod))
        if len(cod) == 1 and rows == [[1]] * len(dom):
            return cls.ar.merge_factory(cod, len(dom))
        return super().__new__(cls)

    def __init__(self, dom: monoidal.Ty, cod: monoidal.Ty, array):
        rows = self.check(dom, cod, array)
        self.array = matrix.Matrix[int](rows, len(dom), len(cod))
        Box.__init__(self, f"Matrix({rows})", dom, cod)

    @staticmethod
    def check(dom: monoidal.Ty, cod: monoidal.Ty, array) -> list[list[int]]:
        """
        The rows of a matrix of paths from ``dom`` to ``cod``, checked.

        >>> x, y = Ty('x'), Ty('y')
        >>> Matrix(x, y, [[1]])
        Traceback (most recent call last):
            ...
        discopy.utils.AxiomError: There is no path from x to y.
        """
        array = getattr(array, "array", array)
        rows = [[index(n) for n in row] for row in getattr(
            array, "tolist", lambda: array)()]
        if len(rows) != len(dom) or any(len(row) != len(cod) for row in rows):
            raise ValueError(messages.MATRIX_SHAPE.format(
                len(dom), len(cod), rows))
        for i, row in enumerate(rows):
            for j, n in enumerate(row):
                if n < 0:
                    raise ValueError(messages.NEGATIVE_PATHS.format(n))
                if n and dom[i:i + 1] != cod[j:j + 1]:
                    raise AxiomError(messages.ILL_TYPED_PATH.format(
                        dom[i:i + 1], cod[j:j + 1]))
        return rows

    def __getnewargs__(self):
        """
        The arguments of :meth:`__new__`, which a pickle reads.

        >>> from pickle import dumps, loads
        >>> x = Ty('x')
        >>> assert loads(dumps(Matrix(x, x, [[2]]))) == Matrix(x, x, [[2]])
        """
        return self.dom, self.cod, self.rows

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate a matrix of paths between types of at most three wires,
        other than a permutation, copy or merge, which construct their own
        box.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.

        >>> from hypothesis import strategies as st
        >>> assert isinstance(Matrix.strategy(), st.SearchStrategy)
        """
        from hypothesis import strategies as st

        atoms = st.lists(cls.atomic_strategy(types), max_size=3).map(
            lambda xs: cls.ob().tensor(*xs))

        @st.composite
        def matrices(draw):
            dom, cod = draw(atoms), draw(atoms)
            rows = [
                [draw(st.integers(0, 2)) if dom[i:i + 1] == cod[j:j + 1]
                 else 0 for j in range(len(cod))]
                for i in range(len(dom))]
            return cls(dom, cod, rows)

        return matrices().filter(lambda m: type(m) is cls)

    @property
    def rows(self) -> list[list[int]]:
        """ The number of paths from each input to each output, as lists. """
        return self.array.array.reshape(
            len(self.dom), len(self.cod)).tolist()

    @property
    def is_identity(self) -> bool:
        """ Whether the matrix is the identity. """
        return self.dom == self.cod and self.rows == [
            [int(i == j) for j in range(len(self.cod))]
            for i in range(len(self.dom))]

    @property
    def size(self) -> int:
        """
        The number of copies and merges the matrix fuses, i.e. of its inputs
        and outputs with other than one path, so that a permutation counts
        zero.

        >>> x = Ty('x')
        >>> assert Copy(x).size == Merge(x).size == 1
        >>> assert Matrix(x, x, [[2]]).size == 2
        """
        rows = self.rows
        columns = [[row[j] for row in rows] for j in range(len(self.cod))]
        return sum(sum(line) != 1 for line in rows + columns)

    def setoid(self):
        if self.is_identity:
            return (), self.dom, self.cod
        return factory_key(type(self)), self.dom, self.cod, tuple(
            map(tuple, self.rows))

    def to_drawing(self):
        """ Draw the copies of each input, a permutation, then the merges. """
        from discopy.drawing import Drawing
        rows = self.rows
        paths = [(i, j) for i, row in enumerate(rows)
                 for j, n in enumerate(row) for _ in range(n)]
        _, perm = finset.Function(
            [j for _, j in paths], finset.Nat(len(paths)),
            finset.Nat(len(self.cod))).factorise()
        copies = Drawing.id().tensor(*(
            self.copy_factory(self.dom[i:i + 1], sum(row)).to_drawing()
            if sum(row) != 1 else Drawing.id(self.dom[i:i + 1].to_drawing())
            for i, row in enumerate(rows)))
        merges = Drawing.id().tensor(*(
            self.merge_factory(self.cod[j:j + 1], n).to_drawing() if n != 1
            else Drawing.id(self.cod[j:j + 1].to_drawing())
            for j, n in enumerate(map(sum, zip(*rows)) if rows
                                  else [0] * len(self.cod))))
        return copies >> Drawing.permutation(perm.dagger(), [
            self.dom[i:i + 1].to_drawing() for i, _ in paths]) >> merges

    def to_tree(self) -> dict:
        """
        Serialise a matrix, see :func:`~discopy.utils.dumps`.

        >>> from discopy.utils import dumps, loads
        >>> x = Ty('x')
        >>> for f in (Matrix(x, x, [[2]]), Copy(x), Noise(x)):
        ...     assert loads(dumps(f)) == f
        """
        return dict(factory=factory_name(type(self)), dom=self.dom.to_tree(),
                    cod=self.cod.to_tree(), array=self.rows)

    @classmethod
    def from_tree(cls, tree: dict) -> Diagram:
        return cls.ar.matrix_factory(
            from_tree(tree['dom']), from_tree(tree['cod']), tree['array'])

    def dagger(self) -> Diagram:
        """ The transpose, i.e. the paths the other way round. """
        return self.ar.from_matrix(
            [list(column) for column in zip(*self.rows)]
            if self.dom else [[]] * len(self.cod), self.cod, self.dom)

    def fuse(self, other: Matrix) -> Diagram:
        """
        The composite with another matrix as one matrix, i.e. the product of
        their arrays.

        Parameters:
            other : The matrix to compose with.

        >>> x = Ty('x')
        >>> assert Merge(x).fuse(Copy(x)) == Matrix(
        ...     x @ x, x @ x, [[1, 1], [1, 1]])
        """
        assert_iscomposable(self, other)
        return self.ar.from_matrix(
            (self.array >> other.array).array.tolist(), self.dom, other.cod)

    def tensor(self, *others):
        """
        Tensoring plumbing with plumbing gives one wider matrix, the direct
        sum of their arrays, from which point the layers are those of an
        ordinary :meth:`~discopy.monoidal.Diagram.tensor`.

        >>> x, y = Ty('x'), Ty('y')
        >>> assert Copy(x).tensor(y, Noise(x)) == Matrix(
        ...     x @ y, x @ x @ y @ x, [[1, 1, 0, 0], [0, 0, 1, 0]])
        """
        arrays, dom, cod, plumbing = [self.array], self.dom, self.cod, 0
        while plumbing < len(others) and (
                isinstance(others[plumbing], monoidal.Ty)
                or self.ar.layer_factory.is_plumbing_box(others[plumbing])
                or isinstance(others[plumbing], Diagram)
                and not others[plumbing].inside):
            other, plumbing = others[plumbing], plumbing + 1
            if isinstance(other, monoidal.Ty) or not other.inside:
                other = other if isinstance(other, monoidal.Ty) else other.dom
                arrays.append(matrix.Matrix[int].id(len(other)))
                dom, cod = dom @ other, cod @ other
                continue
            arrays.append(other.array)
            dom, cod = dom @ other.dom, cod @ other.cod
        result = self if len(arrays) == 1 else self.ar.from_matrix(
            arrays[0].tensor(*arrays[1:]).array.reshape(
                len(dom), len(cod)).tolist(), dom, cod)
        rest = others[plumbing:]
        return result if not rest else result.ar.tensor(result, *rest)

    def __rmatmul__(self, other):
        if not isinstance(other, monoidal.Ty):
            return super().__rmatmul__(other)
        array = matrix.Matrix[int].id(len(other)) @ self.array
        return self.ar.from_matrix(array.array.reshape(
            len(other @ self.dom), len(other @ self.cod)).tolist(),
            other @ self.dom, other @ self.cod)

    def __repr__(self):
        return f"{factory_name(type(self))}"\
            f"({self.dom!r}, {self.cod!r}, {self.rows})"

    def __str__(self):
        return f"Matrix({self.dom}, {self.cod}, {self.rows})"


Layer.plumbing = (monoidal.Ty, Matrix)


class Permutation(symmetric.Permutation, Box):
    """
    A permutation in a biproduct category, i.e. a permutation
    :class:`Matrix`, registered as a virtual subclass so that it keeps the
    constructor of :class:`~discopy.symmetric.Permutation`.

    Parameters:
        dom (monoidal.Ty) : The domain, i.e. the wires to permute.
        perm : The permutation as a :class:`finset.Permutation` or a list.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> assert isinstance(Swap(x, y), Matrix)
    >>> assert Swap(x, y).rows == [[0, 1], [1, 0]]
    >>> assert Swap(x, y) @ Copy(x) == Matrix(
    ...     x @ y @ x, y @ x @ x @ x,
    ...     [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 1]])
    """
    array = property(lambda self: matrix.Matrix[int](
        [[int(k == i) for k in self.perm] for i in range(len(self.dom))],
        len(self.dom), len(self.cod)))
    rows, fuse, tensor = Matrix.rows, Matrix.fuse, Matrix.tensor


Matrix.register(Permutation)


class Swap(Permutation, symmetric.Swap, BinaryBoxConstructor, Box):
    """
    Symmetric swap in a biproduct diagram.

    Parameters:
        left (monoidal.Ty) : The type on the top left and bottom right.
        right (monoidal.Ty) : The type on the top right and bottom left.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> assert Swap(x, y).dagger() == Swap(y, x)
    """


class Copy(Matrix):
    """
    The copy of an atomic type :code:`x` some :code:`n` number of times,
    i.e. the :class:`Matrix` of one row of ``n`` ones.

    Parameters:
        x : The type to copy.
        n : The number of copies.

    Example
    -------
    >>> x = Ty('x')
    >>> assert Copy(x, 3).rows == [[1, 1, 1]] and Copy(x, 0) == Discard(x)
    """
    def __new__(cls, x: monoidal.Ty, n=2, array=None):
        if array is not None:  # rebuilt from the fields of a matrix
            return cls.ar.matrix_factory(x, n, array)
        return super().__new__(cls) if index(n) else\
            cls.discard_factory.__new__(cls.discard_factory, x)

    def __init__(self, x: monoidal.Ty, n=2, array=None):
        if array is not None:  # constructed by Matrix.__new__
            return
        assert_isatomic(x, monoidal.Ty)
        if index(n) < 0:
            raise ValueError(messages.NEGATIVE_PATHS.format(n))
        name = f"Copy({x}" + ("" if n == 2 else f", {n}") + ")" if n\
            else f"Discard({x})"
        Box.__init__(self, name, dom=x, cod=x ** n,
                     draw_as_spider=True, color="black", drawing_name="")

    def __getnewargs__(self):
        """
        The arguments of :meth:`__new__`, which a pickle needs.

        >>> from pickle import dumps, loads
        >>> x = Ty('x')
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

        >>> from hypothesis import strategies as st
        >>> assert isinstance(Copy.strategy(), st.SearchStrategy)
        """
        from hypothesis import strategies as st

        return st.builds(
            cls, cls.atomic_strategy(types), st.sampled_from((2, 3)))

    array = property(lambda self: matrix.Matrix[int](
        [[1] * len(self.cod)], 1, len(self.cod)))

    def to_drawing(self):
        return super(Matrix, self).to_drawing()

    def __repr__(self):
        return f"{factory_name(type(self))}({self.dom!r}, {len(self.cod)})"

    def __str__(self):
        return self.name


class Discard(Copy):
    """
    The discard of an atomic type :code:`x`, i.e. the matrix with one row
    and no column.

    Parameters:
        x : The type to discard.

    Example
    -------
    >>> x = Ty('x')
    >>> assert Discard(x).dagger() == Noise(x)
    """
    def __init__(self, x: monoidal.Ty, n=0, array=None):
        super().__init__(x, n, array)
        if self.cod:
            raise ValueError(messages.NEGATIVE_PATHS.format(len(self.cod)))

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the discard of an atomic type.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.

        >>> from hypothesis import strategies as st
        >>> assert isinstance(Discard.strategy(), st.SearchStrategy)
        """
        return cls.atomic_strategy(types).map(cls)


class Merge(Matrix):
    """
    The merge of :code:`n` copies of an atomic type :code:`x`, i.e. the
    :class:`Matrix` of one column of ``n`` ones.

    Parameters:
        x : The type to merge.
        n : The number of copies.

    Example
    -------
    >>> x = Ty('x')
    >>> assert Merge(x, 3).rows == [[1], [1], [1]] and Merge(x, 0) == Noise(x)
    """
    def __new__(cls, x: monoidal.Ty, n=2, array=None):
        if array is not None:  # rebuilt from the fields of a matrix
            return cls.ar.matrix_factory(x, n, array)
        return super().__new__(cls) if index(n) else\
            cls.noise_factory.__new__(cls.noise_factory, x)

    def __init__(self, x: monoidal.Ty, n=2, array=None):
        if array is not None:  # constructed by Matrix.__new__
            return
        assert_isatomic(x, monoidal.Ty)
        if index(n) < 0:
            raise ValueError(messages.NEGATIVE_PATHS.format(n))
        name = f"Merge({x}" + ("" if n == 2 else f", {n}") + ")" if n\
            else f"Noise({x})"
        Box.__init__(self, name, dom=x ** n, cod=x,
                     draw_as_spider=True, color="black", drawing_name="")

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

        >>> from hypothesis import strategies as st
        >>> assert isinstance(Merge.strategy(), st.SearchStrategy)
        """
        from hypothesis import strategies as st

        return st.builds(
            cls, cls.atomic_strategy(types), st.sampled_from((2, 3)))

    array = property(lambda self: matrix.Matrix[int](
        [[1]] * len(self.dom), len(self.dom), 1))
    to_drawing, __str__ = Copy.to_drawing, Copy.__str__

    def __repr__(self):
        return f"{factory_name(type(self))}({self.cod!r}, {len(self.dom)})"


class Noise(Merge):
    """
    The noise on an atomic type :code:`x`, i.e. the matrix with no row and
    one column: the zero of a biproduct category.

    Parameters:
        x : The type of the noise.

    Example
    -------
    >>> x = Ty('x')
    >>> assert Equation(Noise(x) >> Box('f', x, x), Noise(x))
    """
    def __init__(self, x: monoidal.Ty, n=0, array=None):
        super().__init__(x, n, array)
        if self.dom:
            raise ValueError(messages.NEGATIVE_PATHS.format(len(self.dom)))

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the noise on an atomic type.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.

        >>> from hypothesis import strategies as st
        >>> assert isinstance(Noise.strategy(), st.SearchStrategy)
        """
        return cls.atomic_strategy(types).map(cls)


class Sum(markov.Sum, comarkov.Sum, Box):
    """
    A biproduct sum is a Markov and a comarkov sum, equal to the copy, its
    terms side by side and the merge, see :class:`Diagram`.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.

    Example
    -------
    >>> x = Ty('x')
    >>> f, g = Box('f', x, x), Box('g', x, x)
    >>> assert Equation(Sum((f, g)) >> g, Sum((f >> g, g >> g)))
    """


class Functor(markov.Functor, comarkov.Functor):
    """
    A biproduct functor is a Markov and a comarkov functor, which sends a
    :class:`Matrix` to the matrix of the images of its wires.

    Parameters:
        ob_map (Mapping[monoidal.Ty, monoidal.Ty]) :
            Map from :class:`monoidal.Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain, :code:`Diagram` by default.

    Example
    -------
    Into integer matrices, a box ``f`` goes to the matrix of its components
    and plumbing to its matrix of paths:

    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> F = Functor({x: 1}, {f: [[3]]}, cod=matrix.Matrix[int])
    >>> assert F(Copy(x) >> f @ x >> Merge(x)) == matrix.Matrix[int](
    ...     [[4]], 1, 1)
    >>> G = Functor({x: x @ x}, {f: Matrix(x @ x, x @ x, [[1, 1], [0, 1]])})
    >>> assert G(Matrix(x, x, [[2]])) == Matrix(
    ...     x @ x, x @ x, [[2, 0], [0, 2]])
    """
    dom = cod = Diagram

    def __call__(self, other):
        if not isinstance(other, Matrix)\
                or isinstance(other, symmetric.Permutation):
            return super().__call__(other)
        if hasattr(self.cod.ar, "matrix_factory"):
            doms, cods = list(map(self, other.dom)), list(map(self, other.cod))
            ins = [(i, k) for i, x in enumerate(doms) for k in range(len(x))]
            outs = [(j, k) for j, x in enumerate(cods) for k in range(len(x))]
            rows = other.rows
            return self.cod.ar.from_matrix(
                [[rows[i][j] * (k == m) for j, m in outs] for i, k in ins],
                self(other.dom), self(other.cod))
        if issubclass(self.cod, BiproductCategory):
            return self.cod.matrix(
                other.rows, list(map(self, other.dom)),
                list(map(self, other.cod)))
        if isinstance(other, Copy) and hasattr(self.cod, "copy"):
            return self.cod.copy(self(other.dom), len(other.cod))
        if isinstance(other, Merge) and hasattr(self.cod, "merge"):
            return self.cod.merge(self(other.cod), len(other.dom))
        if hasattr(self.cod, "copy") and hasattr(self.cod, "merge"):
            paths = [(i, j) for i, row in enumerate(other.rows)
                     for j, n in enumerate(row) for _ in range(n)]
            cofunction = getattr(self.cod, "cofunction", None)\
                or MarkovCategory.cofunction.__func__.__get__(self.cod)
            function = getattr(self.cod, "function", None)\
                or ComarkovCategory.function.__func__.__get__(self.cod)
            return cofunction(
                [i for i, _ in paths], list(map(self, other.dom)))\
                >> function(
                    [j for _, j in paths], list(map(self, other.cod)))
        return super().__call__(other)


Diagram.box_factory = Box
Diagram.functor_factory = Functor
Diagram.matrix_factory = Matrix
Diagram.cofunction_factory = Diagram.function_factory = Matrix
Diagram.copy_factory, Diagram.discard_factory = Copy, Discard
Diagram.merge_factory, Diagram.noise_factory = Merge, Noise
Diagram.swap_factory = Swap
Diagram.permutation_factory = Permutation
Diagram.sum_factory = Sum
Id = Diagram.id


class Equation(symmetric.Equation):
    """
    The :class:`symmetric.Equation` of biproduct diagrams, compared by their
    :meth:`Diagram.to_paths`.

    >>> x = Ty('x')
    >>> f = Box('f', x, x)
    >>> assert Equation(Noise(x) >> f, Noise(x))
    >>> assert not Equation(Copy(x) >> Merge(x), Id(x))
    """
    up_to = staticmethod(Diagram.to_paths)


TermBase, Variable, Constant, Application, Kappa, Let = (
    kappa_calculus(Diagram))
Term = Variable | Constant | Application | Kappa | Let


Bubble = Box.from_args
