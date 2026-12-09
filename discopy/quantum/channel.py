# -*- coding: utf-8 -*-
"""
Implements classical-quantum channels.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    CQ
    Channel
    Functor


.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        C
        Q

Note
----
:class:`Channel` implements the classical-quantum processes of
Coecke and Kissinger :cite:`CoeckeKissinger17`.
Objects are given by a quantum dimension :class:`Q` (a.k.a. double wires)
and a classical dimension :class:`C` (a.k.a. single wires).
Arrows are given by arrays of the appropriate shape, see :class:`Channel`.
For example, states of type :class:`Q` are density matrices:

Example
-------
>>> from discopy.quantum import Ket, H
>>> (Ket(0) >> H).eval(mixed=True).round(1)
Channel([0.5+0.j, 0.5+0.j, 0.5+0.j, 0.5+0.j], dom=CQ(), cod=Q(Dim(2)))
"""

from __future__ import annotations

from discopy import frobenius, messages, tensor
from discopy.cat import category
from discopy.frobenius import Box
from discopy.abc import (
    ComarkovCategory, CompactCategory, DaggerMonoidalCategory)
from discopy.matrix import Array, backend
from discopy.quantum.circuit import Wire
from discopy.quantum.gates import Discard, Measure, MixedState, Encode, Scalar
from discopy.tensor import Dim, Tensor
from discopy.utils import (
    export,
    AxiomError, assert_isinstance, assert_iscomposable, factory_name,
    from_tree,
    product, unbiased)


class CQ:
    """
    A classical-quantum dimension is a pair of dimensions
    ``classical`` and ``quantum``.

    Parameters:
        classical (Dim) : Classical dimension of the type.
        quantum (Dim) : Quantum dimension of the type.

    Example
    -------
    >>> CQ(Dim(2), Dim(3)) @ CQ(Dim(4), Dim(5))
    quantum.channel.CQ(classical=Dim(2, 4), quantum=Dim(3, 5))
    """
    def __init__(self, classical=Dim(1), quantum=Dim(1)):
        self.classical, self.quantum = classical, quantum

    @classmethod
    def strategy(cls):
        """
        Generate the unit, a classical bit or a qubit, so that the arrays of
        three of them stay small.

        >>> from hypothesis import find
        >>> assert find(CQ.strategy(), lambda x: x.quantum) == Q(Dim(2))
        """
        from hypothesis import strategies as st

        return st.sampled_from((cls(), C(Dim(2)), Q(Dim(2))))

    @classmethod
    def generator_strategy(cls):
        """
        Generate the types of one wire: a classical bit or a qubit.

        >>> from hypothesis import find
        >>> assert find(CQ.generator_strategy(), lambda _: True) == C(Dim(2))
        """
        from hypothesis import strategies as st

        return st.sampled_from((C(Dim(2)), Q(Dim(2))))

    @property
    def is_atomic(self) -> bool:
        """
        Whether the type is one wire, either classical or quantum.

        >>> assert C(Dim(2)).is_atomic and Q(Dim(3)).is_atomic
        >>> assert not CQ().is_atomic and not CQ(Dim(2), Dim(2)).is_atomic
        """
        return len(self.classical) + len(self.quantum) == 1

    def to_dim(self) -> Dim:
        """
        The underlying dimension of the system, i.e. the classical dimension
        tensored with the square of the quantum dimension.

        Example
        -------
        >>> assert CQ(Dim(2), Dim(3)).to_dim() == Dim(2, 3, 3)
        """
        return self.classical @ self.quantum @ self.quantum

    def __eq__(self, other):
        return isinstance(other, CQ)\
            and self.classical == other.classical\
            and self.quantum == other.quantum

    def __hash__(self):
        return hash(repr(self))

    def __repr__(self):
        return factory_name(type(self))\
            + f"(classical={self.classical!r}, quantum={self.quantum!r})"

    def to_tree(self) -> dict:
        """
        Serialise a classical-quantum dimension, and with it a channel.

        >>> from discopy.utils import dumps, loads
        >>> assert loads(dumps(C(Dim(2)) @ Q(Dim(3)))) == C(Dim(2)) @ Q(Dim(3))
        >>> channel = Channel.id(C(Dim(2)) @ Q(Dim(2)))
        >>> assert loads(dumps(channel)) == channel
        """
        return {"factory": factory_name(type(self)),
                "classical": self.classical.to_tree(),
                "quantum": self.quantum.to_tree()}

    @classmethod
    def from_tree(cls, tree: dict) -> CQ:
        """ Decode a serialised classical-quantum dimension. """
        classical, quantum = map(from_tree, (
            tree["classical"], tree["quantum"]))
        assert_isinstance(classical, Dim)
        assert_isinstance(quantum, Dim)
        return cls(classical, quantum)

    def __str__(self):
        return "CQ()" if not self.classical and not self.quantum\
            else f"Q({self.quantum})" if not self.classical\
            else f"C({self.classical})" if not self.quantum\
            else f"C({self.classical}) @ Q({self.quantum})"

    @classmethod
    def unit(cls) -> CQ:
        return cls(Dim(), quantum=Dim())

    def tensor(self, *others):
        """
        The tensor of a classical-quantum dimension with some ``others``.

        Parameters:
            others : The other types with which to tensor.
        """
        for other in others:
            assert_isinstance(other, CQ)
        classical = self.classical.tensor(*(x.classical for x in others))
        quantum = self.quantum.tensor(*(x.quantum for x in others))
        return CQ(classical, quantum)

    def __matmul__(self, other):
        return self.tensor(other) if isinstance(other, CQ) else NotImplemented

    def __pow__(self, n_times: int) -> CQ:
        """
        The tensor of ``n_times`` copies of a classical-quantum dimension.

        Parameters:
            n_times : The number of copies.

        >>> x = CQ(Dim(2), Dim(3))
        >>> assert x ** 2 == x @ x and x ** 0 == CQ()
        """
        return CQ(self.classical ** n_times, self.quantum ** n_times)

    r = l = property(lambda self: CQ(self.classical[::-1], self.quantum[::-1]))


def C(dim=Dim(1)) -> CQ:
    """
    Syntactic sugar for ``CQ(classical=dim)``, see :class:`CQ`.

    Parameters:
        dim : The dimension of the type.
    """
    return CQ(classical=dim)


def Q(dim=Dim(1)) -> CQ:
    """
    Syntactic sugar for ``CQ(quantum=dim)``, see :class:`CQ`.

    Parameters:
        dim : The dimension of the type.
    """
    return CQ(quantum=dim)


@category
class Channel(
        Array, CompactCategory, ComarkovCategory, DaggerMonoidalCategory):
    """
    A channel is an :class:`~discopy.matrix.Array` with :class:`CQ` types as
    ``dom`` and ``cod``, a sibling of :class:`~discopy.tensor.Tensor` rather
    than one: it is a dagger :class:`~discopy.abc.CompactCategory` and a
    :class:`~discopy.abc.ComarkovCategory`, its :meth:`spiders` the
    classical ones tensored with the double of the quantum ones. It is not
    Markov, hence not a hypergraph category: discarding a copy of a quantum
    wire decoheres it, see :meth:`copy`. Its composition, tensor and dagger
    are those of the tensors it doubles to, see :meth:`to_tensor`.

    Parameters:
        array : The array of shape ``dom.to_dim() @ cod.to_dim()``
                inside the channel.
        dom : The domain of the channel.
        cod : The codomain of the channel.
    """
    ob = CQ
    dtype = complex

    @classmethod
    def checked_params(cls) -> tuple:
        """
        Complex channels, the only ones: the class is its own subscript.

        >>> assert Channel[Channel.checked_params()] is Channel
        """
        return (complex, )

    @classmethod
    # pylint: disable-next=arguments-differ  # a terminal strategy
    def strategy(cls, *, dom=None, cod=None, max_entries=None):
        """
        Generate channels between the types of :meth:`CQ.strategy`, with
        entries zero or one, at most ``max_entries`` of them if given.

        Parameters:
            dom : The domain, drawn if ``None``.
            cod : The codomain, drawn if ``None``.
            max_entries : The most entries a channel has.

        >>> from hypothesis import find
        >>> channel = find(Channel.strategy(dom=Q(Dim(2))), lambda _: True)
        >>> assert channel.dom == Q(Dim(2))
        """
        from hypothesis import strategies as st

        @st.composite
        def channels(draw):
            x = draw(CQ.strategy()) if dom is None else dom
            y = draw(CQ.strategy()) if cod is None else cod
            size = product((x.to_dim() @ y.to_dim()).inside)
            array = draw(st.lists(
                st.integers(0, 1), min_size=size, max_size=size))
            return cls(array, x, y)

        return channels() if max_entries is None else channels().filter(
            lambda channel: channel.array.size <= max_entries)

    @classmethod
    def shape(cls, dom: CQ, cod: CQ) -> tuple:
        """
        One axis for each classical factor and two for each quantum one, of
        the domain then the codomain, see :meth:`CQ.to_dim`.

        >>> assert Channel.shape(C(Dim(2)), Q(Dim(3))) == (2, 3, 3)
        """
        return dom.to_dim().inside + cod.to_dim().inside

    def __reduce__(self):
        """
        Pickle a channel the way a subscripted tensor is, by its state on an
        instance made with ``object.__new__``: ``Matrix.__new__`` takes the
        array, which unpickling an unsubscripted class does not pass it.

        >>> import copy, pickle
        >>> channel = Channel.measure(Dim(2), destructive=False)
        >>> assert pickle.loads(pickle.dumps(channel)) == channel
        >>> assert copy.deepcopy(channel) == channel
        >>> real = Channel[float].id(Q(Dim(2)))
        >>> assert pickle.loads(pickle.dumps(real)) == real
        """
        return object.__reduce__(self)

    def to_tensor(self) -> Tensor:
        """
        The doubling functor from channels to tensors on arrows, as
        :meth:`CQ.to_dim` is on objects: a classical wire goes to one wire
        and a quantum wire to two, and the array is the same. It is
        faithful and strict monoidal up to the interleaving of
        :meth:`tensor`, and :meth:`then` and :meth:`dagger` compute through
        it.

        >>> f = Channel.double(Tensor[complex]([0, 1, 1, 0], Dim(2), Dim(2)))
        >>> assert (f >> f).to_tensor() == f.to_tensor() >> f.to_tensor()
        >>> assert f.dagger().to_tensor() == f.to_tensor().dagger()
        """
        return Tensor[self.dtype](
            self.array, self.dom.to_dim(), self.cod.to_dim())

    @classmethod
    def id(cls, dom=CQ()) -> Channel:
        assert_isinstance(dom, CQ)
        return cls(Tensor[cls.dtype].id(dom.to_dim()).array, dom, dom)

    @classmethod
    def zero(cls, dom: CQ, cod: CQ) -> Channel:
        """
        The zero channel, the zero tensor of the underlying dimensions.

        >>> x, y = C(Dim(2)), Q(Dim(2))
        >>> f = Channel.id(x)
        >>> assert f + Channel.zero(x, x) == f
        >>> assert f >> Channel.zero(x, y) == Channel.zero(x, y)
        """
        assert_isinstance(dom, CQ)
        assert_isinstance(cod, CQ)
        return cls(Tensor[cls.dtype].zero(
            dom.to_dim(), cod.to_dim()).array, dom, cod)

    @unbiased
    def then(self, other: Channel) -> Channel:
        assert_isinstance(other, type(self))
        assert_iscomposable(self, other)
        array = (self.to_tensor() >> other.to_tensor()).array
        return type(self)(array, self.dom, other.cod)

    def dagger(self) -> Channel:
        return type(self)(self.to_tensor().dagger().array, self.cod, self.dom)

    @property
    def dims(self) -> list[int]:
        """
        The number of axes in each of the six blocks that make up the shape
        of a channel, i.e. the classical then twice the quantum dimension of
        its domain, then the same for its codomain.

        Example
        -------
        >>> Channel.id(C(Dim(2, 2)) @ Q(Dim(2))).dims
        [2, 1, 1, 2, 1, 1]
        """
        return [len(dim) for cq in (self.dom, self.cod)
                for dim in (cq.classical, cq.quantum, cq.quantum)]

    @unbiased
    def tensor(self, other: Channel) -> Channel:
        """
        The tensor of two channels, given by interleaving the classical and
        quantum wires of their underlying tensors.
        """
        assert_isinstance(other, type(self))
        left, right = self.dims, other.dims
        offsets, index = [], 0
        for size in left + right:
            offsets.append(index)
            index += size
        permutation = [
            axis for block in range(len(left))
            for start, size in [
                (offsets[block], left[block]),
                (offsets[len(left) + block], right[block])]
            for axis in range(start, start + size)]
        with backend() as np:
            array = np.moveaxis(
                np.tensordot(self.array, other.array, 0),
                permutation, range(len(permutation)))
        return type(self)(array, self.dom @ other.dom, self.cod @ other.cod)

    @classmethod
    def swap(cls, left, right) -> Channel:
        """ The swap of the classical and of the doubled quantum wires. """
        array = (Tensor.swap(left.classical, right.classical)
                 @ Tensor.swap(left.quantum, right.quantum)
                 @ Tensor.swap(left.quantum, right.quantum)).array
        return cls(array, left @ right, right @ left)

    braid = swap

    @classmethod
    def permutation(cls, xs, doms) -> Channel:
        """ The permutation of the classical and the doubled quantum wires.
        """
        dom = cls.ob.unit().tensor(*doms)
        cod = cls.ob.unit().tensor(*(doms[i] for i in xs))
        array = (Tensor.permutation(xs, [x.classical for x in doms])
                 @ Tensor.permutation(xs, [x.quantum for x in doms])
                 @ Tensor.permutation(xs, [x.quantum for x in doms])).array
        return cls(array, dom, cod)

    @classmethod
    def cups(cls, left, right):
        """ The cups of the classical and the doubled quantum wires. """
        return cls.single(Tensor.cups(left.classical, right.classical))\
            @ cls.double(Tensor.cups(left.quantum, right.quantum))

    @classmethod
    def caps(cls, left, right):
        """
        The caps, the dagger of :meth:`cups`.

        >>> x = C(Dim(2)) @ Q(Dim(2))
        >>> snake = x @ Channel.caps(x.r, x) >> Channel.cups(x, x.r) @ x
        >>> assert snake == Channel.id(x)
        """
        return cls.cups(left, right).dagger()

    @classmethod
    def copy(cls, x: CQ, n: int = 2) -> Channel:
        """
        The ``n`` copies of ``x`` in the computational basis, i.e. the copy
        spider on its classical wires and the doubling of the copy spider
        on its quantum ones, with :meth:`discard` for no copy at all.

        Copying a quantum wire is an isometry, not a unitary: it does not
        clone a state, it copies its basis vectors, so that discarding a
        copy decoheres the state that is left.

        Parameters:
            x : The type to copy.
            n : The number of copies.

        Example
        -------
        >>> bit, qubit = C(Dim(2)), Q(Dim(2))
        >>> decohere = Channel.measure(Dim(2)) >> Channel.encode(Dim(2))
        >>> assert Channel.copy(qubit) >> Channel.discard(qubit) @ qubit\\
        ...     == decohere != Channel.id(qubit)
        >>> assert Channel.copy(bit) >> Channel.discard(bit) @ bit\\
        ...     == Channel.id(bit)

        So the copy of a quantum wire is counital only up to decoherence,
        and a channel is not a :class:`~discopy.abc.MarkovCategory`.
        """
        if not n:
            return cls.discard(x)
        return cls.single(Tensor[cls.dtype].copy(x.classical, n))\
            @ cls.double(Tensor[cls.dtype].copy(x.quantum, n))

    @classmethod
    def twist(cls, dom: CQ) -> Channel:
        """
        The twist of a classical-quantum dimension, i.e. the identity, that
        of its classical dimension tensored with the double of that of its
        quantum one, as the twist of a tensor is.

        Parameters:
            dom : The classical-quantum dimension to twist.

        Example
        -------
        >>> x = CQ(Dim(2), Dim(3))
        >>> assert Channel.twist(x) == Channel.single(Tensor.id(Dim(2)))\\
        ...     @ Channel.double(Tensor.id(Dim(3)))
        """
        return cls.id(dom)

    @classmethod
    def spiders(cls, n_legs_in: int, n_legs_out: int, typ: CQ, phase=None
                ) -> Channel:
        """
        The spiders of a classical-quantum dimension, i.e. the classical
        spiders of its classical dimension tensored with the double of the
        spiders of its quantum one, and with them :meth:`copy` and
        :meth:`merge`.

        Parameters:
            n_legs_in : The number of legs in for each spider.
            n_legs_out : The number of legs out for each spider.
            typ : The type of the spiders.
            phase : The phase of the spiders, as for
                :meth:`~discopy.tensor.Tensor.spiders`.

        Example
        -------
        >>> x = CQ(Dim(2), Dim(3))
        >>> assert Channel.spiders(1, 2, x)\\
        ...     == Channel.single(Tensor.spiders(1, 2, Dim(2)))\\
        ...     @ Channel.double(Tensor.spiders(1, 2, Dim(3)))
        >>> bit = C(Dim(2))
        >>> assert Channel.copy(bit) >> Channel.merge(bit)\\
        ...     == Channel.single(Tensor.copy(Dim(2)) >> Tensor.merge(Dim(2)))
        """
        return cls.single(Tensor.spiders(
            n_legs_in, n_legs_out, typ.classical, phase))\
            @ cls.double(Tensor.spiders(
                n_legs_in, n_legs_out, typ.quantum, phase))

    @classmethod
    def merge(cls, x: CQ, n: int = 2) -> Channel:
        """
        The merge of ``n`` copies of ``x``, the spider with ``n`` legs in
        and one out, whose unit for ``n = 0`` is the double of the quantum
        spider rather than the dagger of :meth:`discard`.

        >>> bit = C(Dim(2))
        >>> assert Channel.merge(bit) == Channel.copy(bit).dagger()
        """
        return cls.spiders(n, 1, x)

    l = property(lambda self: self.transpose(left=True))
    r = property(lambda self: self.transpose(left=False))

    def trace(self, n=None, left=False, *, dom=None, cod=None, mem=None
              ) -> Channel:
        """
        The trace of a channel over a classical-quantum memory ``mem``, i.e.
        the trace of its classical dimension and that of both copies of its
        quantum one, made of :meth:`cups` and :meth:`caps`. A channel is
        traced in the keyword form of
        :meth:`~discopy.abc.FeedbackCategory.feedback` only: a
        :class:`CQ` has no length for ``n`` to count objects of.

        Parameters:
            n : Not taken, the memory being ``mem``.
            left : Whether to trace the first objects rather than the last.
            dom : The domain of the trace, what ``mem`` leaves by default.
            cod : The codomain of the trace, what ``mem`` leaves by default.
            mem : The memory to trace over.

        Example
        -------
        >>> x = CQ(Dim(2), Dim(3))
        >>> assert Channel.swap(x, x).trace(mem=x) == Channel.id(x)\\
        ...     == Channel.swap(x, x).trace(mem=x, left=True)
        >>> assert Channel.id(x @ x).trace(mem=x) == Channel.id(x) @ Channel(
        ...     18, CQ(), CQ())
        >>> Channel.id(x).trace()  # doctest: +ELLIPSIS
        Traceback (most recent call last):
            ...
        TypeError: A channel is traced over a memory mem, e.g. ...
        """
        if n is not None or mem is None:
            raise TypeError(messages.CQ_TRACE)
        k, m = len(mem.classical), len(mem.quantum)
        rest = [CQ(x.classical[k:], x.quantum[m:]) if left else CQ(
            x.classical[:len(x.classical) - k], x.quantum[:len(x.quantum) - m])
            for x in (self.dom, self.cod)]
        dom, cod = (y if x is None else x for x, y in zip((dom, cod), rest))
        if (self.dom, self.cod) != (
                (mem @ dom, mem @ cod) if left else (dom @ mem, cod @ mem)):
            raise AxiomError(messages.NOT_TRACEABLE.format(self, mem))
        cls = type(self)
        if left:
            return cls.caps(mem.r, mem) @ cls.id(dom)\
                >> cls.id(mem.r) @ self >> cls.cups(mem.r, mem) @ cls.id(cod)
        return cls.id(dom) @ cls.caps(mem, mem.r)\
            >> self @ cls.id(mem.r) >> cls.id(cod) @ cls.cups(mem, mem.r)

    @classmethod
    def measure(cls, dim: Dim, destructive=True) -> Channel:
        """
        Measure a quantum dimension into a classical dimension.

        Parameters:
            dim : The dimension of the quantum system to measure.
            destructive : Whether the measurement discards the qubits.

        Note
        ----
        Measuring in the computational basis is the copy spider of the
        classical structure it induces, with the two legs in given by the
        double wire of ``Q(dim)``.
        """
        if not dim:
            return cls.id()
        if len(dim) > 1:
            return cls.measure(dim[:1], destructive)\
                @ cls.measure(dim[1:], destructive)
        n_legs_out = 2 if destructive else 4
        array = Tensor[cls.dtype].copy(dim, n_legs_out).array
        cod = C(dim) if destructive else C(dim) @ Q(dim)
        return cls(array, Q(dim), cod)

    @classmethod
    def encode(cls, dim: Dim, constructive=True) -> Channel:
        """
        Encode a classical dimension into a quantum dimension.

        Parameters:
            dim : The dimension of the classical system to encode.
            constructive : Whether the encoding prepares fresh qubits.
        """
        return cls.measure(dim, destructive=constructive).dagger()

    @classmethod
    def double(cls, quantum: Tensor) -> Channel:
        """
        Construct a pure quantum channel by doubling a given tensor.

        Parameters:
            quantum : The tensor from which to make a pure quantum channel.
        """
        array = (quantum @ quantum.conjugate(diagrammatic=False)).array
        return cls(array, Q(quantum.dom), Q(quantum.cod))

    @classmethod
    def single(cls, classical: Tensor) -> Channel:
        """
        Construct a pure classical channel from a given tensor.

        Parameters:
            classical : The tensor from which to make a pure classical channel.
        """
        return cls(classical.array, C(classical.dom), C(classical.cod))

    @classmethod
    def discard(cls, dom: CQ) -> Channel:
        """
        Construct the channel that traces out the quantum dimension and takes
        the marginal distribution over the classical dimension.

        Parameters:
            dom : The classical-quantum dimension to discard.
        """
        with backend() as np:
            array = np.tensordot(
                np.ones(dom.classical.inside), Tensor.id(dom.quantum).array, 0)
        return cls(array, dom, CQ())


for law in (
        "trace_vanishing", "trace_superposing_left", "trace_superposing_right",
        "trace_naturality_left", "trace_naturality_right",
        "trace_dinaturality_left", "trace_dinaturality_right",
        "trace_iteration_left", "trace_iteration_right", "trace_duals",
        "vanishing", "joining", "strength", "tightening", "sliding",
        "currying_left", "currying_right", "currying_eta_left",
        "currying_eta_right", "currying_naturality_left",
        "currying_naturality_right", "currying_symmetry",
        "exponential_symmetry_left", "exponential_symmetry_right",
        "trace_left", "trace_right",
        "curry_left", "curry_right", "ev_left", "ev_right"):
    setattr(Channel, law, getattr(Channel, law).inapplicable(
        messages.CQ_HAS_NO_WIRES))


class Functor(tensor.Functor):
    """
    A channel functor is a tensor functor into classical-quantum channels.

    Parameters:
        ob_map (dict[cat.Ob, CQ]) : The object mapping.
        ar_map (dict[cat.Box, array]) : The arrow mapping.
        dom : The domain of the functor.
        dtype : The datatype for the codomain ``Channel[dtype]``.
    """
    dom, cod = frobenius.Diagram, Channel
    requires = CompactCategory

    def __call__(self, other):
        if isinstance(other, Wire):
            return (Q if other.is_quantum else C)(Dim(other.dim))
        if isinstance(other, tensor.Permutation):
            doms = list(map(self, other.dom))
            return self.cod.permutation(other.perm, doms)
        if not isinstance(other, Box):
            return frobenius.Functor.__call__(self, other)
        if isinstance(other, Discard):
            return self.cod.discard(self(other.dom))
        if isinstance(other, Measure):
            measure = self.cod.measure(
                self(other.dom).quantum, destructive=other.destructive)
            measure = measure @ self.cod.discard(C(self(other.dom).classical))\
                if other.override_bits else measure
            return measure
        if isinstance(other, (MixedState, Encode)):
            return self(other.dagger()).dagger()
        if isinstance(other, Scalar):
            scalar = other.array if other.is_mixed else abs(other.array) ** 2
            return self.cod(scalar, CQ(), CQ())
        if not other.is_mixed and other.is_classical:
            dom, cod = self(other.dom).classical, self(other.cod).classical
            return self.cod.single(
                Tensor[self.dtype](other.eval().array, dom, cod))
        if not other.is_mixed:
            dom, cod = self(other.dom).quantum, self(other.cod).quantum
            return self.cod.double(
                Tensor[self.dtype](other.eval().array, dom, cod))
        if isinstance(other, tensor.Box):
            return self.cod(other.array, self(other.dom), self(other.cod))
        return frobenius.Functor.__call__(self, other)


export(__name__)
