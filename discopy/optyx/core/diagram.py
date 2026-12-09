"""

Overview
--------

Optyx diagrams combine three diagrammatic calculi:

- :class:`zw` calculus: for infinite-dimensional systems (Mode type), \
with generators :class:`zw.Z`, :class:`zw.W`, creations and selections.
- :class:`photonic` calculus: for linear optics (Mode type), with generators \
:class:`photonic.BS` and :class:`photonic.Phase`.
- :class:`zx` calculus: for qubit systems (Bit type), with generators \
:class:`zx.Z` and :class:`zx.X`.

Mode and Bit types can moreover be combined using :class:`DualRail`
or other instances of :class:`Box`.
Note that the permanent method is only defined for a subclass
of :class:`zw` diagrams, including :class:`photonic` circuits.
These are also known as QPath diagrams [FC23]_,
or matrices with creations and annihilation.
They are implemented in the :class:`path.Matrix` class,
with an interface :class:`backends.PercevalBackend`
or the internal evaluation method :class:`eval`.
The DisCoPy class :class:`tensor.Diagram` is used as an
implementation of tensor networks,
with dimensions as types and tensors as boxes,
with an interface :class:`backends.QuimbBackend`
or the internal evaluation method :class:`eval`.
Linear optical circuits, built from the generators of :class:`photonic`,
can be evaluated as tensor networks,
since the Kraus map of each gate is a :class:`zw` diagram.


Types
-------------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Mode
    Bit
    Ty

Generators and diagrams
------------------------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Diagram
    Box
    Swap
    Scalar
    DualRail
    Feedback

Other classes
-------------
.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    EmbeddingTensor

Functions
----------
.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    dual_rail
    embedding_tensor
    unqualified_repr

Examples of usage
------------------

**Creating diagrams**

We can create and draw Optyx diagrams using the syntax of
the Discopy package [FTC21]_. Sequential composition of
boxes is done using the :code:`<<` operator:

>>> from discopy.optyx.core.zw import Create, W
>>> split_photon = Create(1) >> W(2)
>>> split_photon.draw(doctest="docs/_static/optyx/seq_comp_example.svg")

.. image:: /_static/optyx/seq_comp_example.svg
    :align: center

We can also compose boxes in parallel (tensor) using the :code:`@` operator :

>>> from discopy.optyx.photonic import BS, Phase
>>> beam_splitter_phase = (BS @ Phase(0.5)).get_kraus()
>>> beam_splitter_phase.draw(
...     doctest="docs/_static/optyx/parallel_comp_example.svg")

.. image:: /_static/optyx/parallel_comp_example.svg
    :align: center

A beam-splitter from the :class:`photonic` calculus can be
expressed using the :class:`zw` calculus:

>>> from discopy.optyx.photonic import BS
>>> beam_splitter = BS.get_kraus()
>>> beam_splitter.draw(doctest="docs/_static/optyx/bs_zw.svg")

.. image:: /_static/optyx/bs_zw.svg
    :align: center

Optyx diagrams can combine the generators from
:class:`zw` (Mode type),
:class:`photonic` (Mode type) and :class:`zx` calculi (Bit type).
We can check their equivalence as tensors.

**Branching Law**

Let's check the branching law from [FC23]_.

>>> from discopy.optyx.core.zw import Create, W
>>> from discopy.optyx.utils.misc import compare_arrays_of_different_sizes
>>> branching_l = Create(1) >> W(2)
>>> branching_r = Create(1) @ Create(0) + Create(0) @ Create(1)

>>> assert compare_arrays_of_different_sizes(\\
...     branching_l.to_tensor().eval().array,\\
...     branching_r.to_tensor().eval().array,\\
... )

**Hong-Ou-Mandel Effect**

The :code:`to_tensor` method supports evaluation of
diagrams like the Hong-Ou-Mandel effect:

>>> from discopy.optyx.core.zw import ZBox, SWAP, W, Select, Id
>>> Zb_i = ZBox(1,1,np.array([1, 1j/(np.sqrt(2))]))
>>> Zb_1 = ZBox(1,1,np.array([1, 1/(np.sqrt(2))]))
>>> beam_splitter = W(2) @ W(2) >> \\
...               Zb_i @ Zb_1 @ Zb_1 @ Zb_i >> \\
...               Id(1) @ SWAP @ Id(1) >> \\
...               W(2).dagger() @ W(2).dagger()
>>> Hong_Ou_Mandel = Create(1) @ Create(1) >> \\
...                beam_splitter >> \\
...                Select(1) @ Select(1)
>>> assert compare_arrays_of_different_sizes(\\
...             Hong_Ou_Mandel.to_tensor().eval().array,\\
...             np.array([0]))

**Permanent evaluation for QPath diagrams**

The :code:`to_path` method supports evaluation by
calculating a permanent of an underlying matrix:

>>> from discopy.optyx.core.zw import Create, W
>>> counit_l = W(2) >> Select(0) @ Id(Mode(1))
>>> counit_r = W(2) >> Id(Mode(1)) @ Select(0)
>>> assert counit_l.to_path().eval(2) == counit_r.to_path().eval(2)

References
-----------
.. [FC23] de Felice, G., & Coecke, B. (2023). Quantum Linear Optics via \
String Diagrams. In Proceedings 19th International Conference on \
Quantum Physics and Logic, Wolfson College, Oxford, UK, \
27 June - 1 July 2022 (pp. 83-100). Open Publishing Association.
.. [KW20] Kissinger, A., & Wetering, J. (2020). PyZX: Large Scale \
Automated Diagrammatic Reasoning. In  Proceedings 16th \
International Conference on Quantum Physics and Logic, \
Chapman University, Orange, CA, USA., 10-14 June 2019 \
(pp. 229-241). Open Publishing Association.
.. [Gray18] Gray, J. (2018). quimb: A python package \
for quantum information and many-body calculations. \
Journal of Open Source Software, 3(29), 819.
.. [FGL+23] Heurtel, N., Fyrillas, A., Gliniasty, G., \
Le Bihan, R., Malherbe, S., Pailhas, M., Bertasi, E., \
Bourdoncle, B., Emeriau, P.E., Mezher, R., Music, L., \
Belabas, N., Valiron, B., Senellart, P., Mansfield, S., \
& Senellart, J. (2023). Perceval: A Software Platform \
for Discrete Variable Photonic Quantum Computing. Quantum, 7, 931.
.. [FTC21] de Felice, G., Toumi, A., & Coecke, B. (2021). \
DisCoPy: Monoidal Categories in Python. In  Proceedings Z \
of the 3rd Annual International Applied Category Theory \
Conference 2020,  Cambridge, USA, 6-10th July 2020 (pp. \
183-197). Open Publishing Association.
.. [FSP+23] de Felice, G., Shaikh, R., Poór, B., Yeh, L., \
Wang, Q., & Coecke, B. (2023). Light-Matter Interaction \
in the ZXW Calculus. In  Proceedings of the Twentieth \
International Conference on Quantum Physics and Logic, \
Paris, France, 17-21st July 2023 (pp. 20-46). \
Open Publishing Association.
.. [FPY+24] de Felice, G., Poór, B., Yeh, L., & \
Cashman, W. (2024). Fusion and flow: formal protocols to \
reliably build photonic graph states. arXiv \
preprint arXiv:2409.13541.
"""

from __future__ import annotations

from copy import deepcopy
from enum import Enum
from typing import List, Tuple, Iterable

import numpy as np
from sympy import lambdify
from sympy.core import Symbol
from discopy import (
    compact, monoidal, symmetric, frobenius, tensor, hypergraph, messages
)
from discopy.abc import (
    DaggerMonoidalCategory, DelayCategory, FeedbackCategory)
from discopy import stream as monoidal_stream
from discopy.cat import category, rsubs
from discopy.frobenius import Dim
from discopy.matrix import backend, repr_nonfinite
from discopy.optyx.utils.misc import hashable
from discopy.utils import (
    export, AxiomError, assert_istraceable, factory_name, from_tree)
from discopy.quantum.gates import format_number
from discopy.optyx.core import path
from discopy.optyx.utils.misc import (
    BasisTransition,
    calculate_right_offset,
    get_max_dim_for_box,
    is_identity
)

MAX_DIM = 10


class PhotonNumberPreservation(Enum):
    """This is used as a flag to indicate how a box acts
    on the incoming photons. Used by the tensor network building
    algorithm to determine the bond dimensions / truncations
    based on number of photons in the past light
    cone of the Box to minimise the truncation dimensions.

    LO: Linear Optical - preserves photon number between input and output
    NON_LO: Does not preserve photon number between input and output
    CUSTOM: Custom behaviour defined by the user
                (a box need to implement a method)
    QUBIT: Qubit - does not act on photons
    """

    LO = "lo"
    NON_LO = "non_lo"
    CUSTOM = "custom"
    QUBIT = "qubit"


class Ob(frobenius.Wire):
    """
    Basic object in an optyx Diagram: bit or mode, delayed as a stream is,
    with a time step.
    """


@category
class Ty(frobenius.Ty):
    """Optical and (qu)bit types.

    Equality is structural rather than nominal: a :class:`Mode` or
    :class:`Bit` equals the plain :class:`Ty` with the same objects,
    mirroring :class:`~discopy.monoidal.PRO`.
    """

    Atom = Ob

    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None):
        """
        Generate a bit or a mode.

        >>> from hypothesis import find
        >>> assert find(Ty.generator_strategy(), lambda x: True) == bit
        >>> assert find(Mode.generator_strategy(), lambda x: True) == mode
        """
        # pylint: disable=unused-argument  # an optyx type has one colour
        from hypothesis import strategies as st

        if cls is not Ty:
            return st.just(cls(1))  # ty: ignore[invalid-argument-type]
        return st.sampled_from(("bit", "mode")).map(cls)

    @classmethod
    def cast(cls, atoms):
        """
        Cast into an optyx type: a :class:`Mode` or a :class:`Bit` takes the
        plain :class:`Ty` of its wires too, since equality is structural, and
        refuses those of the other.

        >>> assert Mode.cast(Ty("mode")) == mode
        >>> Mode.cast(bit)  # doctest: +ELLIPSIS
        Traceback (most recent call last):
        ...
        TypeError: Expected optyx.core.diagram.Mode, got ...Bit instead.
        """
        if cls not in (Mode, Bit):
            return super().cast(atoms)
        result = frobenius.Ty.cast.__func__(Ty, atoms)
        name = cls(1).inside[0].name
        if any(x.name != name for x in result.inside):
            raise TypeError(messages.TYPE_ERROR.format(
                factory_name(cls), factory_name(type(atoms))))
        return result

    def __eq__(self, other):
        return isinstance(other, Ty) and self.inside == other.inside\
            and (self.dom, self.cod) == (other.dom, other.cod)

    def __hash__(self):
        return hash((Ty, self.inside, self.dom, self.cod))


class Mode(Ty):
    """Optical mode interpreted as the infinite space with countable basis"""
    serialised_attrs = ("n", )

    def __init__(self, n=0):
        self.n = n
        super().__init__(*["mode" for _ in range(n)])

    def __repr__(self):
        return f"{factory_name(type(self))}({self.n})"

    def to_tree(self) -> dict:
        return {"factory": factory_name(type(self)), "n": self.n}

    @classmethod
    def from_tree(cls, tree: dict):
        if "n" in tree:
            return cls(tree["n"])
        # a monoidal tree, or an outdated one listing its objects
        return cls(len(tree["inside"] if "inside" in tree
                       else tree["objects"]))


class Bit(Ty):
    """Qubit type interpreted as the two dimensional complext vector space"""
    serialised_attrs = ("n", )

    def __init__(self, n=0):
        self.n = n
        super().__init__(*["bit" for _ in range(n)])

    def __repr__(self):
        return f"{factory_name(type(self))}({self.n})"

    to_tree = Mode.to_tree
    from_tree = classmethod(Mode.from_tree.__func__)


@category
class Diagram(frobenius.Diagram):
    """Optyx diagram combining :class:`zw`,
    :class:`zx` and
    :class:`photonic` calculi."""

    grad = tensor.Diagram.grad
    __pow__ = monoidal.Ty.__pow__
    Trace = classmethod(frobenius.Diagram.dual_trace.__func__)

    waiting = DelayCategory.waiting.failing(messages.OPTYX_FEEDBACK)
    feedback_right = FeedbackCategory.feedback_right.failing(
        messages.OPTYX_FEEDBACK)

    @classmethod
    def environment(cls) -> dict:
        """
        The namespace of :class:`~discopy.testable.Testable` with the public
        names of :mod:`~discopy.optyx.core.zx` and
        :mod:`~discopy.optyx.core.zw` under those of this module, so that the
        string of a diagram, which names its generators, reads back.

        The two modules both name a class ``ZBox``, and ``ZBox`` here is
        :class:`zw.ZBox <discopy.optyx.core.zw.ZBox>`: the string of a
        diagram holding a :class:`zx.ZBox <discopy.optyx.core.zx.ZBox>`
        reads back in the namespace of :mod:`~discopy.optyx.core.zx` only.

        >>> from discopy.optyx.core.zw import W, ZBox
        >>> d = DualRail() >> ZBox(2, 1, [1, 1j]) >> W(2)
        >>> assert eval(str(d), Diagram.environment()) == d
        """
        # pylint: disable-next=import-outside-toplevel  # they import this
        from discopy.optyx.core import zw, zx
        public = lambda module: {
            name: value for name, value in vars(module).items()
            if not name.startswith("_")}
        environment = super().environment()
        return public(zx) | public(zw) | environment

    def trace(self, n=1, left=False) -> Diagram:
        """
        The trace of the last ``n`` wires, the first when ``left``, bent with
        the cups and caps of the category, see
        :meth:`~discopy.pivotal.Diagram.dual_trace`: its
        :meth:`feedback` is a delayed loop of its own.

        Parameters:
            n : The number of wires to trace.
            left : Whether to trace on the left rather than the right.
        """
        assert_istraceable(self, n, left)
        result = self
        for _ in range(n):
            result = self.Trace(result, left)
        return result

    @classmethod
    def Cup(cls, left: Ty, right: Ty) -> Spider:
        """
        The cup of an optyx type is its spider with two legs in, as in any
        frobenius category, and its cap the spider with two legs out:
        :meth:`trace` bends its wires with both.

        >>> assert Diagram.cups(mode, mode) == Spider(2, 0, mode)
        >>> assert Diagram.caps(bit, bit) == Spider(0, 2, bit)
        """
        left.assert_isadjoint(right)
        return cls.Spider(2, 0, left)

    @classmethod
    def Cap(cls, left: Ty, right: Ty) -> Spider:
        """
        The cap of an optyx type, the dagger of its cup.

        Example
        -------
        >>> assert Diagram.Cap(mode, mode) == Diagram.Cup(mode, mode).dagger()
        """
        left.assert_isadjoint(right)
        return cls.Spider(0, 2, left)

    def conjugate(self) -> Diagram:
        """Conjugates every box in the diagram"""
        return symmetric.Functor(
            ob_map=lambda x: x,
            ar_map=lambda f: f.conjugate(),
            cod=Diagram,
            dom=Diagram,
        )(self)

    def to_path(self, dtype: type = complex):
        """Returns the :class:`Matrix` normal form
        of a :class:`Diagram`, or a formal
        :class:`~discopy.optyx.core.path.Sum` of them for a sum of diagrams.
        In other words, it is the underlying matrix
        representation of a :class:`path` and :class:`photonic` diagrams.

        Feedback loops have no path semantics: they raise, asking for the
        diagram to be unrolled first.
        """
        return symmetric.Functor(
            ob_map=len,
            ar_map=lambda f: f.to_path(dtype),
            cod=path.Matrix[dtype],
        )(self)

    def feedback(self, dom=None, cod=None, mem=None,
                 state=None, effect=None) -> Diagram:
        """
        Feed the last `mem` outputs of a diagram from `dom @ mem`
        to `cod @ mem` back into its last `mem` inputs,
        one time step later.

        Parameters:
            dom : The domain of the result, `arg.dom[:-len(mem)]` by default.
            cod : The codomain of the result, `arg.cod[:-len(mem)]`
                by default.
            mem : The memory type fed back, `arg.cod[-1:]` by default.
            state : The boundary plugged in the input memory before the first
                time step of :meth:`unroll`, a diagram with `cod == mem`.
                `None` gives :meth:`Feedback.default_state`, the identity on
                `mem`, which leaves the wire open.
            effect : The boundary plugged in the output memory after the last
                time step, a diagram with `dom == mem`. `None` gives
                :meth:`Feedback.default_effect`, the identity on `mem` here
                and :class:`~discopy.optyx.channel.Discard` for a channel
                diagram.

        The boundaries are set here and read back by :meth:`boundary`:
        :meth:`unroll` plugs them by default and can override them per
        call, since they are extracted either way.

        >>> wait = Diagram.swap(mode, mode).feedback()
        >>> assert wait.dom == wait.cod == mode
        >>> assert wait.mem == mode
        >>> assert wait.state == wait.effect == Diagram.id(mode)

        Left as the identity, the memory stays open, so unrolling puts it
        at the end of the domain and of the codomain — two time steps of one
        mode each, plus the memory:

        >>> assert wait.unroll(1).dom == wait.unroll(1).cod == mode ** 3

        Give it a state and an effect and unrolling plugs them, closing the
        memory: the loop becomes a delay line emitting `Create(1)` first.

        >>> from discopy.optyx.core.zw import Create, Select
        >>> delay = Diagram.swap(mode, mode).feedback(
        ...     state=Create(1), effect=Select(0))
        >>> assert delay.unroll(1).dom == delay.unroll(1).cod == mode ** 2
        >>> assert delay.state == Create(1) and delay.effect == Select(0)

        To unroll the same loop against other boundaries, override them at
        :meth:`unroll` — `False` opens the memory again:

        >>> assert delay.unroll(1, state=False, effect=False) \\
        ...     == wait.unroll(1)
        """
        return self.Feedback(
            self, dom=dom, cod=cod, mem=mem, state=state, effect=effect)

    def boundary(self):
        """
        The initial state and final effect of a stateful diagram: the pair
        of tensors of each feedback loop's :attr:`Feedback.state` and
        :attr:`Feedback.effect`, in memory order — a loop's own memory
        before its nested loops', layers left to right. A diagram with no
        loop has the empty boundary.

        >>> from discopy.optyx.core.zw import Create, Select
        >>> delay = Diagram.swap(mode, mode).feedback(
        ...     state=Create(1), effect=Select(0))
        >>> assert delay.boundary() == (Create(1), Select(0))
        >>> assert Diagram.id(mode).boundary() \\
        ...     == (Diagram.id(Ty()), Diagram.id(Ty()))
        """
        def loops(inside):
            for box in inside.boxes:
                if isinstance(box, self.Feedback):
                    yield box
                    yield from loops(box.arg)

        collected = tuple(loops(self))
        empty = self.id(type(self.dom)())
        return tuple(
            empty.tensor(*(getattr(loop, attr) for loop in collected))
            for attr in ("state", "effect"))

    def unroll(self, n_steps: int = 1, state=None, effect=None) \
            -> Diagram:
        """
        Unroll the feedback loops of a diagram `n_steps` times, by
        interpreting it as a :class:`~discopy.stream.Stream`: every box maps
        to the constant stream and every :class:`Feedback` loop moves its
        memory from the wires to the memory of the stream.

        As in :meth:`~discopy.stream.Stream.unroll`, `n_steps` counts
        unrollings rather than time steps, so `unroll(0)` is one time step
        and `unroll(n)` is `n + 1` of them.

        Each loop's :attr:`Feedback.state` is plugged in its input memory
        before the first time step and its :attr:`Feedback.effect` in its
        output memory after the last one, read off by :meth:`boundary` —
        and, since they are extracted anyway, overridable per call at no
        cost. A memory whose boundary is the identity stays open, at the
        end of the domain and of the codomain.

        Parameters:
            n_steps : The number of unrollings, one fewer than the number of
                time steps.
            state : The initial state plugged in the input memory. `None`
                uses the loops' own from :meth:`boundary`, `False` the
                identity, which leaves the memory open, and a diagram with
                `cod == mem` replaces it, over the whole memory.
            effect : The final effect plugged in the output memory the same
                way, a diagram with `dom == mem`.

        A feedback loop over a swap acts as a delay line: it outputs its
        `state` at the first time step, then its previous input.

        >>> import numpy as np
        >>> from discopy.optyx.core.zw import Create, Select
        >>> wait = Diagram.swap(mode, mode).feedback(
        ...     state=Create(1), effect=Select(0))
        >>> assert wait.unroll(1).dom == wait.unroll(1).cod == mode ** 2
        >>> amplitude = (Create(0, 0) >> wait.unroll(1) >> Select(1, 0)\\
        ...     ).to_tensor().eval().array
        >>> assert np.isclose(amplitude, 1)

        """
        if n_steps < 0:
            raise ValueError("n_steps must be at least 0.")
        stream_factory = monoidal_stream.Stream[self.ar]
        ty_factory = stream_factory.ob

        def to_stream(inside):
            def ar_map(box):
                if not isinstance(box, self.Feedback):
                    return box
                inner = to_stream(box.arg)
                return stream_factory(
                    inner.now, dom=ty_factory(box.dom),
                    cod=ty_factory(box.cod),
                    mem=ty_factory(box.mem) @ inner.mem)
            return monoidal.Functor(
                ob_map=lambda x: x, ar_map=ar_map,
                dom=self.ar, cod=stream_factory)(inside)

        stream = to_stream(self)
        unrolled = stream.unroll(n_steps).now
        mem = stream.mem.now
        dom = unrolled.dom[:len(unrolled.dom) - len(mem)]
        cod = unrolled.cod[:len(unrolled.cod) - len(mem)]
        initial, final = self.boundary()
        if state is not None:
            initial = self.id(mem) if state is False else state
        if effect is not None:
            final = self.id(mem) if effect is False else effect
        return self.id(dom) @ initial >> unrolled >> self.id(cod) @ final

    def one_step(self) -> Diagram:
        """
        The feedback normal form: one time step with every loop opened, from
        `dom @ mem` to `cod @ mem`, with no :class:`Feedback` box left and
        the memory at the boundary.

        It is `unroll(0, state=False, effect=False)`: zero unrollings is
        one time step, and `False` opens both boundaries, leaving the
        memory on the wires rather than plugging it.

        >>> step = Diagram.swap(mode, mode)
        >>> wait = step.feedback()
        >>> assert wait.one_step() == step
        >>> from discopy.optyx.core.zw import Create
        >>> assert wait.Feedback(step, state=Create(1)).one_step()\\
        ...     == step
        """
        return self.unroll(0, state=False, effect=False)

    def simplify(self) -> Diagram:
        """
        Reduce the number of swaps by translating back and forth to
        :class:`Hypergraph`, scanning once from each boundary and picking
        the diagram with the fewest swaps — the diagram itself in case of
        a tie, so simplifying never adds a crossing.

        The scan from the codomain goes through the dagger, so a diagram
        with a box that has none (e.g. a feedback loop) is only scanned
        from the domain.

        >>> swaps = Diagram.swap(bit, bit) >> Diagram.swap(bit, bit)
        >>> assert swaps.simplify() == Diagram.id(bit @ bit)
        """
        def n_swaps(diagram):
            return sum(box.crossings for box in diagram.boxes
                       if isinstance(box, Permutation))

        graph = self.Hypergraph[self.ar]
        candidates = [self, graph.from_diagram(self).to_diagram()]
        try:
            candidates.append(
                graph.from_diagram(self.dagger()).to_diagram().dagger())
        except NotImplementedError:
            pass
        return min(candidates, key=n_swaps)

    # pylint: disable=too-many-locals
    def to_tensor(
        self, input_dims: list = None
    ) -> tensor.Diagram:
        """Returns a :class:`tensor.Diagram` for evaluation"""
        from discopy.optyx.core import zw

        if input_dims is None:
            input_dims = [2 for _ in range(len(self.dom))]
        else:
            assert len(self.dom) == len(input_dims), (
                "Input dims length does not match number of input wires"
            )
        layer_dims = input_dims

        if is_identity(self):
            return tensor.Diagram.id(Dim(*[int(i) for i in layer_dims]))

        number_of_input_layer_wires = len(self.dom)
        prev_layers: List[Tuple[int, Box]] = []
        for i, (box, left_offset) in enumerate(zip(self.boxes, self.offsets)):
            right_offset = calculate_right_offset(
                number_of_input_layer_wires, left_offset, len(box.dom)
            )

            max_dim = get_max_dim_for_box(
                left_offset,
                box,
                right_offset,
                input_dims,
                prev_layers
            )
            dims_in = layer_dims[left_offset:left_offset + len(box.dom)]
            dims_out = [max_dim if i > max_dim else i
                        for i in box.determine_output_dimensions(dims_in)]

            prev_layers += [
                (left_offset, replacement_box) for replacement_box in
                box.photon_number_transform(dims_in, dims_out)
            ]

            left = Dim()
            if left_offset > 0:
                left = Dim(*[int(i) for i in layer_dims[0:left_offset]])
            right = Dim()
            if left_offset + len(box.dom) < number_of_input_layer_wires:
                right = Dim(
                    *[int(i) for i in layer_dims[left_offset + len(box.dom):
                                                 number_of_input_layer_wires]]
                )

            number_of_input_layer_wires += -len(box.dom) + len(box.cod)
            cod_layer_dims = (
                layer_dims[0:left_offset]
                + dims_out
                + layer_dims[left_offset + len(box.dom):]
            )
            diagram_ = left @ box.truncation(dims_in, dims_out) @ right

            if i == 0:
                diagram = diagram_
            else:
                diagram = diagram >> diagram_

            layer_dims = cod_layer_dims

        zboxes = tensor.Id(Dim(1))

        for c in diagram.cod:
            zboxes @= zw.ZBox(1, 1, lambda i: 1).truncation(
                input_dims=[int(c.inside[0])], output_dims=[int(c.inside[0])]
            )
        diagram >>= zboxes
        return diagram

    @classmethod
    def from_bosonic_operator(
        cls,
        n_modes,
        operators,
        scalar=1
    ):  # pragma: no cover
        """Create a :class:`zw` diagram from a bosonic operator."""
        from discopy.optyx.core import zw

        d = cls.id(Mode(n_modes))
        annil = zw.Split(2) >> zw.Select(1) @ zw.Id(1)
        create = annil.dagger()
        for idx, dagger in operators:
            if not 0 <= idx < n_modes:
                raise ValueError(f"Index {idx} out of bounds.")
            box = create if dagger else annil
            d = d >> zw.Id(idx) @ box @ zw.Id(n_modes - idx - 1)

        if scalar != 1:
            d = Scalar(scalar) @ d
        return d

    def to_pyzx(self):
        from discopy.optyx.core import zx

        try:
            zx_diagram = zx.ZXDiagram(
                dom=self.dom,
                cod=self.cod,
                inside=self.inside,
            )
        except TypeError as error:
            raise NotImplementedError(
                "Conversion to PyZX is not implemented for this diagram."
            ) from error
        return zx_diagram.to_pyzx()

    def inflate(self, d):
        r"""
        Translates from an indistinguishable setting
        to a distinguishable one. For a map on :math:`F(\mathbb{C})`,
        obtain a map on :math:`F(\mathbb{C})^{\widetilde{\otimes} d}`.
        """
        assert isinstance(d, int), "Dimension must be an integer"
        assert d > 0, "Dimension must be positive"

        def ob(x):
            return Ty.tensor(
                *(o**d if o.inside[0].name == "mode" else o for o in x)
            )

        return symmetric.Functor(
            ob_map=ob,
            ar_map=lambda f: f.inflate(d),
            cod=Diagram,
            dom=Diagram,
        )(self)


def array_backend(array) -> str:
    """The name of the :func:`~discopy.matrix.backend` an array belongs to,
    read from the module of its type.

    >>> assert array_backend(np.zeros(2)) == array_backend([0]) == "numpy"
    """
    return {"torch": "pytorch", "jax": "jax", "jaxlib": "jax",
            "tensorflow": "tensorflow"}.get(
                type(array).__module__.split(".")[0], "numpy")


def unqualified_repr(box) -> str:
    """
    The representation of a box with its class named as its own module
    binds it, which a box built from its arguments takes as its string, so
    that the string reads back after ``from <module> import *``.

    >>> assert unqualified_repr(DualRail()) == str(DualRail()) == "DualRail()"
    """
    return repr(box).replace(factory_name(type(box)), type(box).__name__, 1)


@Diagram.extend
class Box(frobenius.Box, Diagram):
    """A box in an optyx diagram.

    A box can be defined through an :code:`array`, which will inform
    :code:`Box.truncation()`, :code:`Box.dagger()`, :code:`Box.conjugate()`
    and :code:`Box.determine_output_dimensions()`. The box needs to have
    fixed dom and cod, and the tensor fixed dimensions. Usually used for
    zx boxes (Bit) with tensors with dims of 2.
    """

    array = None

    def __init__(self, name, dom, cod, array=None, **params):
        self.array = np.asarray(array) if isinstance(array, (list, tuple))\
            else array
        super().__init__(name, dom, cod, **params)
        self.photon_preservation_behaviour = PhotonNumberPreservation.NON_LO

    @classmethod
    # pylint: disable-next=arguments-differ  # a terminal strategy
    def strategy(cls, *, types=None, dom=None, cod=None):
        """
        Generate the boxes of an optyx diagram: one of the generators of
        :mod:`~discopy.optyx.core.zx` and :mod:`~discopy.optyx.core.zw`
        that has the boundary asked for, or a free box named by an
        identifier.

        Parameters:
            types : The strategy to draw a boundary from, that of
                :class:`Ty` if ``None``.
            dom : The domain, drawn if ``None``.
            cod : The codomain, drawn if ``None``.

        Example
        -------
        >>> from hypothesis import find
        >>> from discopy.optyx.core.zw import W
        >>> assert find(Box.strategy(dom=mode, cod=mode @ mode),
        ...             lambda box: isinstance(box, W)) == W(2)

        Given ``types``, every boundary is drawn from them, free boxes only:

        >>> from hypothesis import strategies as st
        >>> modes = Box.strategy(types=st.just(mode))
        >>> find(modes, lambda box: box.cod != mode)  # doctest: +ELLIPSIS
        Traceback (most recent call last):
        ...
        hypothesis.errors.NoSuchExample: No examples found ...
        """
        from hypothesis import strategies as st

        # pylint: disable-next=import-outside-toplevel  # they import this
        from discopy.optyx.core import zw, zx

        given, types = types, Ty.strategy() if types is None else types
        sample = (
            zx.Z(1, 2, .25), zx.X(2, 1), zx.Z(0, 1, .5), zx.And(), zx.Or(),
            zw.W(2), zw.W(2, is_dagger=True), zw.ZBox(1, 2), zw.Create(1),
            zw.Create(2, 0), zw.Select(1), zw.Endo(.5j), zw.Add(2),
            zw.Multiply(), zw.Divide(), zw.Mod2(), Scalar(2), DualRail(),
            PhotonThresholdDetector())
        gates = [] if given is not None else [
            box for box in sample
            if dom in (None, box.dom) and cod in (None, box.cod)]
        doms = types if dom is None else st.just(dom)
        cods = types if cod is None else st.just(cod)
        boxes = st.tuples(st.uuids(), doms, cods).map(
            lambda args: cls(f"f_{args[0].hex}", args[1], args[2]))
        return st.one_of(st.sampled_from(gates), boxes) if gates else boxes

    def photon_number_transform(
        self, dims_in: list[int], dims_out: list[int]
    ) -> Box:
        if (
            self.photon_preservation_behaviour ==
            PhotonNumberPreservation.LO or
            self.photon_preservation_behaviour ==
            PhotonNumberPreservation.QUBIT
        ):
            return [self]
        if self.photon_preservation_behaviour != \
                PhotonNumberPreservation.NON_LO:
            raise NotImplementedError(
                f"{self.__class__.__name__} does not implement "
                "photon_number_transform method"
            )

        from discopy.optyx.core.zw import Create, Select

        return_list = []
        if len(dims_in) > 0:
            return_list.append(
                Select(*[int(i) for i in np.array(dims_in)-1])
            )
        if len(dims_out) > 0:
            return_list.append(
                Create(*[int(i) for i in np.array(dims_out)-1])
            )
        return return_list

    @classmethod
    def get_perm(cls, n, d):
        """Interleave :code:`n` wires into :code:`d` inflated copies."""
        return sorted(sorted(list(range(n))), key=lambda i: i % d)

    def inflate(self, d):
        r"""
        Translates from an indistinguishable setting
        to a distinguishable one. For a map on :math:`F(\mathbb{C})`,
        obtain a map on :math:`F(\mathbb{C})^{\widetilde{\otimes} d}`.
        """

        return (
            Diagram.permutation(self.get_perm(len(self.dom)*d, d),
                                self.dom**d) >>
            self**d >>
            Diagram.permutation(self.get_perm(len(self.cod)*d, d),
                                self.cod**d).dagger()
        )

    def conjugate(self) -> Box:
        """Conjugate the box.
        Inheriting boxes should implement this method.
        Otherwise it is defined by the array."""
        if self.array is not None:
            return self.rebuild(array=self.array.conjugate())
        raise NotImplementedError(
            f"{self.__class__.__name__} does not support conjugation"
        )

    def dagger(self) -> Box:
        """Return the dagger of the box.

        As for :meth:`~discopy.cat.Box.dagger`, the dagger keeps the name
        and flips :code:`is_dagger`, so the dagger of the dagger is the box
        itself. Its array is the :meth:`array_adjoint`, and its
        :meth:`truncation` the dagger of the truncation of the box. A box
        with no array is the dagger of :mod:`~discopy.cat`, e.g. a free box.

        A box declares itself self-adjoint with ``is_dagger=None``, as
        :data:`~discopy.quantum.gates.SWAP` does, and is then its own dagger.

        >>> f = Box("f", bit, bit @ bit, array=np.arange(8).reshape(2, 2, 2))
        >>> print(f[::-1])
        f[::-1]
        >>> assert f[::-1][::-1] == f and f[::-1].is_dagger
        >>> assert (f[::-1][::-1].array == f.array).all()
        >>> assert f[::-1].truncation() == f.truncation()[::-1]
        >>> g = Box("g", bit, mode)
        >>> assert g[::-1].dom == mode and g[::-1][::-1] == g
        """
        if self.is_dagger is None:
            return self
        if self.array is not None:
            return self.rebuild(
                dom=self.cod, cod=self.dom, is_dagger=not self.is_dagger,
                array=self.array_adjoint())
        return super().dagger()

    def array_adjoint(self):
        """The conjugate transpose of the array: an array with an axis per
        wire has its codomain axes moved before its domain axes, in order,
        any other is transposed as a matrix.

        It is taken by the backend of the array, whichever is active, so a
        PyTorch array keeps its gradient.

        >>> f = Box("f", bit, bit @ bit, array=np.arange(8).reshape(2, 2, 2))
        >>> assert f.array_adjoint()[1, 0, 0] == f.array[0, 1, 0]
        """
        dom, cod = len(self.dom), len(self.cod)
        with backend(array_backend(self.array)) as module:
            if self.array.ndim != dom + cod:
                return module.conj(self.array.T)
            return module.conj(module.moveaxis(
                self.array, list(range(dom + cod)),
                [*range(cod, dom + cod), *range(cod)]))

    def __repr__(self):
        result = super().__repr__()
        if self.array is None or result.endswith(".dagger()"):
            return result
        array = f"array={repr_nonfinite(self.array.tolist())}"
        if "array" in self.fields():
            return result.replace(f"array={self.array!r}", array, 1)
        return f"{result[:-1]}, {array})"

    def to_tree(self) -> dict:
        tree = super().to_tree()
        if self.array is not None:
            array = self.array
            if hasattr(array, "detach"):  # a PyTorch tensor, maybe on a GPU
                array = array.detach().cpu()
            tree["array"] = np.asarray(array).tolist()
        if self.is_dagger is None:
            tree["is_dagger"] = None
        return tree

    @classmethod
    def from_tree(cls, tree: dict) -> Box:
        box = super().from_tree(tree)
        if "array" in tree:
            box.array = np.asarray(tree["array"])
        return box

    @staticmethod
    def array_wire_dims(ty: Ty, dims: list[int] = None) -> list[int]:
        """Per-wire dimensions of `ty` for an array-backed box: `bit`
        wires are always 2, `mode` wires take the requested dimension
        in `dims` (defaulting to 2, the only dimension a `mode` wire
        can have without one)."""
        if dims is None:
            dims = [2] * len(ty)
        return [
            2 if ob.name == "bit" else int(d)
            for ob, d in zip(ty.inside, dims)
        ]

    def array_truncation(
        self, input_dims: list[int], output_dims: list[int]
    ) -> tensor.Box:
        """`truncation` for a box defined by its `array`: that of a dagger
        is the dagger of the truncation of the box it daggers."""
        if output_dims is None:
            output_dims = self.determine_output_dimensions(input_dims or [])
        if self.is_dagger:
            return self.dagger().array_truncation(
                self.array_wire_dims(self.cod, output_dims),
                None if input_dims is None
                else self.array_wire_dims(self.dom, input_dims)).dagger()
        dom_dims = self.array_wire_dims(self.dom, input_dims)
        cod_dims = self.array_wire_dims(self.cod, output_dims)
        expected_size = (
            int(np.prod(dom_dims, dtype=int))
            * int(np.prod(cod_dims, dtype=int))
        )
        size = int(np.prod(np.shape(self.array), dtype=int))
        if size != expected_size:
            raise ValueError(
                f"{self.name}: array of size {size}"
                f" does not match dom={Dim(*dom_dims)}, cod={Dim(*cod_dims)}."
            )
        return tensor.Box(
            self.name,
            dom=Dim(*dom_dims),
            cod=Dim(*cod_dims),
            data=self.array,
        )

    def truncation(
        self, input_dims: list[int] = None, output_dims: list[int] = None
    ) -> tensor.Box:
        """Create a tensor in the semantics of a ZW diagram.
        Inheriting boxes should implement this method.
        Otherwise it is defined by the array."""
        if self.array is not None:
            return self.array_truncation(input_dims, output_dims)

        if input_dims is None:
            raise ValueError("Input dimensions must be provided.")

        if output_dims is None:
            output_dims = self.determine_output_dimensions(input_dims)

        if self.is_dagger:
            input_dims, output_dims = output_dims, input_dims

        shape = (
            *[int(i) for i in output_dims],
            *[int(i) for i in input_dims]
        )
        result_matrix = np.zeros(shape, dtype=complex)

        input_ranges = [range(int(d)) for d in input_dims]
        input_combinations = np.array(
            np.meshgrid(*input_ranges)).T.reshape(-1, len(input_dims)) \
            if input_ranges else np.array([[]])

        non_zero_indices = []
        for inp in map(tuple, input_combinations):
            for trans in self.truncation_specification(
                inp, tuple(output_dims)
            ):
                idx = tuple(trans.out + inp)
                non_zero_indices.append((idx, trans.amp))

        if non_zero_indices:
            configs, coeffs = map(np.array, zip(*non_zero_indices))
            idx = tuple(configs.T)
            result_matrix[idx] = coeffs

        out_dims = Dim(*[int(i) for i in output_dims])
        in_dims = Dim(*[int(i) for i in input_dims])

        if self.is_dagger:
            return tensor.Box(self.name, out_dims, in_dims, result_matrix)
        return tensor.Box(
            self.name, out_dims, in_dims, result_matrix
        ).dagger()

    def determine_output_dimensions(self, input_dims: list[int]) -> list[int]:
        """Determine the output dimensions based on the input dimensions.
        The generators of ZW affect the dimensions
        of the output tensor diagrams.
        Inheriting boxes should implement this method.
        Otherwise it is defined by the array."""
        if self.array is not None:
            if all(ob.name == "bit" for ob in self.cod.inside):
                return [2] * len(self.cod)
            if len(self.dom) == len(self.cod):
                return input_dims
            if len(self.dom) == 0:
                array = np.asarray(self.array)
                if array.ndim == len(self.cod):
                    return [
                        2 if ob.name == "bit" else int(d)
                        for ob, d in zip(self.cod.inside, array.shape)
                    ]
            raise NotImplementedError(
                f"{self.__class__.__name__} cannot infer output "
                "dimensions for this array-backed box from its input "
                "dimensions alone; call truncation(output_dims=...) "
                "explicitly."
            )
        raise NotImplementedError(
            f"{self.__class__.__name__} does not support "
            "determine_output_dimensions"
        )

    def to_path(self, dtype=complex):
        """Convert the box to a (Q)path representation.
        It can only be defined for zw boxes which are also part of
        the QPath graphical language
        """
        raise NotImplementedError(
            f"{self.__class__.__name__} does not support to_path"
        )

    def grad(self, var):
        raise NotImplementedError(
            f"{self.__class__.__name__} does not support grad"
        )

    def lambdify(self, *symbols, **kwargs):
        # Non-symbolic gates can be returned directly
        return lambda *xs: self

    def subs(self, *args) -> Diagram:
        syms, exprs = zip(*args)
        return self.lambdify(*syms)(*exprs)

    def truncation_specification(
        self,
        inp: Tuple[int, ...] = None,
        max_output_dims: Tuple[int, ...] = None
    ) -> Iterable[BasisTransition]:
        pass


@Diagram.extend
class Spider(frobenius.Spider, Box):
    """Abstract spider (dagger-SCFA)

    No amplitudes, or no phases.
    """

    draw_as_spider = True
    color = "green"
    photon_preservation_behaviour = PhotonNumberPreservation.NON_LO

    def conjugate(self):
        return self

    def determine_output_dimensions(self, input_dims: list[int]) -> list[int]:
        if isinstance(self.cod, Bit):
            return [2] * len(self.cod)
        else:
            if len(self.dom) == 0:
                return [2 for _ in range(len(self.cod))]
            return [min(input_dims) for _ in range(len(self.cod))]

    def truncation(
        self, input_dims: list[int] = None, output_dims: list[int] = None
    ) -> tensor.Box:
        """
        Create a tensor in the semantics of a ZW/ZX diagram depending
        on the domain and codomain type.

        The truncation is defined as a tensor.Spider with
        EmbeddingTensor layers to fix the dimensions of the spider to
        the lowest dimension of the input wires.
        """
        if isinstance(self.cod, Bit) and isinstance(self.dom, Bit):
            return tensor.Spider(len(self.dom), len(self.cod), Dim(2))

        if input_dims is None:
            raise ValueError("Input dimensions must be provided.")

        spider_dim = min(input_dims) if len(self.dom) > 0 else 2

        # get the embedding layer
        embedding_layer = tensor.Id(1)
        for input_dim in input_dims:
            embedding_layer @= (
                EmbeddingTensor(input_dim, spider_dim)
                if input_dim > spider_dim
                else tensor.Id(Dim(int(input_dim)))
            )

        return embedding_layer >> tensor.Spider(
            len(self.dom), len(self.cod), Dim(int(spider_dim))
        )


@Diagram.extend
class Sum(  # ty: ignore[inconsistent-mro]
        symmetric.Diagram.Sum, Box):
    """
    Formal sum of optyx diagrams
    """

    def conjugate(self):
        return self.Sum(
            tuple(term.conjugate() for term in self.terms),
            self.dom, self.cod)

    def to_path(self, dtype: type = complex):
        return Diagram.to_path(self, dtype)

    def inflate(self, d):
        return Diagram.inflate(self, d)

    def eval(self, n_photons=0, permanent=None, dtype=complex):
        """Evaluate the sum of diagrams on the ``n_photons`` sector."""
        permanent = path.npperm if permanent is None else permanent
        return self.to_path(dtype).eval(n_photons, permanent)

    def to_tensor(self, input_dims=None):
        if not self.terms:
            input_dims = [2] * len(self.dom) if input_dims is None \
                else input_dims
            assert len(self.dom) == len(input_dims), (
                "Input dims length does not match number of input wires"
            )
            dom = Dim(*input_dims)
            cod = Dim(*[2] * len(self.cod))
            return tensor.Box(
                "0", dom, cod,
                np.zeros((*dom.inside, *cod.inside), dtype=complex))

        terms = [t.to_tensor(input_dims) for t in self]
        cods = [list(t.cod.inside) for t in terms]

        # figure out the max dims for each idx and set it for all the terms
        max_dims = [
            max(c[i] if len(c) > 0 else 0 for c in cods)
            for i in range(len(cods[0]))
        ]

        # modify the diagrams for all the terms
        # add an embedding layer for each wire to fix the cods
        for i, term in enumerate(terms):
            embedding_layer = tensor.Id(1)
            for wire, d in enumerate(term.cod):
                embedding_layer = embedding_layer @ EmbeddingTensor(
                    d.inside[0], max_dims[wire]
                )
            terms[i] = terms[i] >> embedding_layer
            terms[i].cod = Dim(*max_dims)

        # assemble the diagram
        for i, term in enumerate(terms):
            if i == 0:
                diagram = term
            else:
                diagram += term
        return diagram

    def grad(self, var, **params):
        """Gradient with respect to :code:`var`."""
        if var not in self.free_symbols:
            return self.Sum((), self.dom, self.cod)
        return sum(term.grad(var, **params) for term in self.terms)


@Diagram.extend
class Permutation(frobenius.Permutation, Box):
    """
    Permutation of the wires of an optyx diagram, the plumbing that a layer
    makes of swaps and the identity wires around them.

    Example
    -------
    >>> perm = mode @ Swap(mode, bit)
    >>> assert isinstance(perm, Permutation) and list(perm.perm) == [0, 2, 1]
    >>> assert perm.determine_output_dimensions([2, 3, 4]) == [2, 4, 3]
    """

    def __init__(self, dom, perm):
        super().__init__(dom, perm)
        self.photon_preservation_behaviour = PhotonNumberPreservation.LO

    @property
    def crossings(self) -> int:
        """
        The number of pairs of wires that cross, i.e. of swaps the
        permutation decomposes into.

        >>> assert Swap(bit, bit).crossings == 1
        >>> assert Permutation(bit ** 3, [2, 0, 1]).crossings == 2
        """
        size = len(self.perm)
        return sum(self.perm[i] > self.perm[j]
                   for i in range(size) for j in range(i + 1, size))

    def conjugate(self):
        return self

    def to_path(self, dtype: type = complex):
        size = len(self.dom)
        return path.Matrix[dtype]([int(self.perm[j] == i)
                                   for i in range(size) for j in range(size)],
                                  size, size)

    def determine_output_dimensions(self, input_dims: list[int]) -> list[int]:
        """Determine the output dimensions based on the input dimensions."""
        return [input_dims[i] for i in self.perm]

    def truncation(
        # pylint: disable-next=unused-argument  # overrides Box.truncation
        self, input_dims: list[int] = None, output_dims: list[int] = None
    ) -> tensor.Box:
        return tensor.Permutation(
            Dim(*[int(dim) for dim in input_dims]), self.perm)


@Diagram.extend
class Swap(Permutation, frobenius.Swap, Box):
    """Swap in optyx diagram"""

    photon_preservation_behaviour = PhotonNumberPreservation.LO

    def __init__(self, left, right):
        frobenius.Swap.__init__(self, left, right)

    def conjugate(self):
        return self

    def to_path(self, dtype: type = complex):
        return path.Matrix[dtype]([0, 1, 1, 0], 2, 2)

    def determine_output_dimensions(self, input_dims: list[int]) -> list[int]:
        """Determine the output dimensions based on the input dimensions."""
        return input_dims[::-1]

    def truncation(
        self, input_dims: list[int] = None, output_dims: list[int] = None
    ) -> tensor.Box:
        return tensor.Diagram.Swap(
            Dim(int(input_dims[0])), Dim(int(input_dims[1])))


class Scalar(Box):
    """
    Scalar in a diagram

    Example
    -------
    >>> from discopy.optyx.core.path import Matrix
    >>> from discopy.optyx.core.zw import Create, Select
    >>> from discopy.optyx.photonic import BS
    >>> assert Scalar(0.45).to_path() == Matrix(
    ...     [], dom=0, cod=0,
    ...     creations=(), selections=(),
    ...     normalisation=1, scalar=0.45)
    >>> s = Scalar(- 1j * 2 ** (1/2)) @ Create(1, 1) >> \\
    ...     BS.get_kraus() >> Select(2, 0)
    >>> assert np.isclose(s.to_path().eval().array[0], 1)
    """

    serialised_attrs = ("scalar", "dom", "cod", "is_dagger", "time_step")

    def __init__(self, scalar: complex | Symbol):
        if getattr(scalar, "free_symbols", None):
            self.scalar = scalar
        else:
            self.scalar = complex(scalar)
        super().__init__(
            name="scalar", dom=Mode(0), cod=Mode(0), data=self.scalar
        )
        self.photon_preservation_behaviour = PhotonNumberPreservation.LO

    def conjugate(self):
        return Scalar(self.scalar.conjugate()).delay(self.time_step or 0)

    def __str__(self):
        return f"scalar({format_number(self.data)})"

    def to_path(self, dtype: type = complex):
        return path.Matrix[dtype]([], 0, 0, scalar=self.scalar)

    def dagger(self) -> Diagram:
        return Scalar(self.scalar.conjugate()).delay(self.time_step or 0)

    def inflate(self, d):
        return self

    def subs(self, *args):
        data = rsubs(self.scalar, *args)
        return Scalar(data)

    def grad(self, var, **params):
        """Gradient with respect to :code:`var`."""
        # pylint: disable=unused-argument  # the signature of Diagram.grad
        if var not in self.free_symbols:
            return Sum((), self.dom, self.cod)
        return Scalar(self.scalar.diff(var))

    def lambdify(self, *symbols, **kwargs):
        return lambda *xs: type(self)(
            lambdify(symbols, self.scalar, **kwargs)(*xs)
        )

    def truncation(
        self, input_dims: list[int] = None, output_dims: list[int] = None
    ) -> tensor.Box:
        return tensor.Box(self.name, Dim(1), Dim(1), [self.scalar])

    def determine_output_dimensions(
        self, input_dims: list[int] = None
    ) -> list[int]:
        """Determine the output dimensions"""
        return []


class DualRail(Box):
    """
    A map from :code:`Bit` to :code:`Mode` using the dual rail encoding.
    """

    serialised_attrs = (
        "is_dagger", "internal_state", "dom", "cod", "time_step")
    __str__ = unqualified_repr

    def __init__(self,
                 is_dagger=False,
                 internal_state=None):
        dom = Mode(2) if is_dagger else Bit(1)
        cod = Bit(1) if is_dagger else Mode(2)
        super().__init__("2R", dom, cod)
        self.internal_state = None if internal_state is None\
            else np.asarray(internal_state).tolist()
        self.is_dagger = is_dagger
        self.photon_preservation_behaviour = \
            PhotonNumberPreservation.CUSTOM

    def setoid(self):
        """
        The internal state of the photon is in no other component, so two
        encodings in different states were equal.

        >>> assert DualRail() != DualRail(internal_state=[1, 0])
        >>> assert DualRail() == DualRail()
        """
        return super().setoid() + (hashable(self.internal_state), )

    def photon_number_transform(self, dims_in, dims_out):
        from discopy.optyx.core.zw import Create
        from discopy.optyx.core.zx import Z

        prev_layers = []
        prev_layers.append(Z(1, 0) if not self.is_dagger else Z(0, 1))
        prev_layers.append(Create(1) if not self.is_dagger else Z(1, 0))
        box = deepcopy(self)
        if not self.is_dagger:
            box.dom = Mode(1)
        prev_layers.append(box)
        return prev_layers if not self.is_dagger else prev_layers[::-1]

    def conjugate(self):
        return self

    def truncation_specification(
        self,
        inp: Tuple[int, ...] = None,
        max_output_dims: Tuple[int, ...] = None
    ) -> Iterable[BasisTransition]:
        out = (1, 0) if inp[0] == 0 else (0, 1)
        yield BasisTransition(
            out=out,
            amp=1.0
        )

    def determine_output_dimensions(self,
                                    input_dims: list[int]) -> list[int]:
        """Determine the output dimensions"""
        if self.is_dagger:
            return [2]
        return [2, 2]

    def inflate(self, d):
        from discopy.optyx.core.zw import W, Endo

        assert self.internal_state is not None, \
            "Internal state must be provided"
        assert len(self.internal_state) == d, \
            "Internal state must be of len d"

        dgrm = DualRail() >> Diagram.tensor(
            *[
                (W(d) >>
                 Diagram.tensor(*[Endo(d_i) for d_i in self.internal_state]))
                for _ in range(2)
            ]
        )
        if self.is_dagger:
            return dgrm.dagger()
        return dgrm

    def dagger(self) -> Diagram:
        return DualRail(not self.is_dagger,
                        internal_state=self.internal_state).delay(
                            self.time_step or 0)


class PhotonThresholdDetector(Box):
    """
    Photon-number non-resolving detector from mode to bit.
    Detects whether one or more photons are present.
    """

    serialised_attrs = ("is_dagger", "dom", "cod", "time_step")
    __str__ = unqualified_repr

    def __init__(self, is_dagger=False):
        if is_dagger:
            super().__init__("PTD dagger", Bit(1), Mode(1))
        else:
            super().__init__("PTD", Mode(1), Bit(1))
        self.is_dagger = is_dagger
        self.photon_preservation_behaviour = \
            PhotonNumberPreservation.CUSTOM

    def photon_number_transform(self, dims_in, dims_out):
        from discopy.optyx.core.zw import Create, Select
        from discopy.optyx.core.zx import Z

        prev_layers = []
        if self.is_dagger:
            prev_layers.append(Z(1, 0))
            prev_layers.append(Create(dims_out[0]-1))
        else:
            prev_layers.append(Select(0))
            prev_layers.append(Z(0, 1))
        return prev_layers

    def truncation_specification(
        self,
        inp: Tuple[int, ...] = None,
        max_output_dims: Tuple[int, ...] = None
    ) -> Iterable[BasisTransition]:
        yield BasisTransition(
            out=(0,) if inp[0] == 0 else (1,),
            amp=1.0
        )

    def determine_output_dimensions(self, input_dims):
        if self.is_dagger:
            return [MAX_DIM] * len(input_dims)
        return [2] * len(input_dims)

    def conjugate(self):
        return self

    def dagger(self):
        return PhotonThresholdDetector(not self.is_dagger).delay(
            self.time_step or 0)

    def inflate(self, d):
        from discopy.optyx.core.zw import Add
        dgrm = Add(d) >> PhotonThresholdDetector()
        if self.is_dagger:
            return dgrm.dagger()
        return dgrm


class EmbeddingTensor(tensor.Box):
    """
    Embedding tensor for fixing the dimensions of the output tensor.
    """

    serialised_attrs = (
        "input_dim", "output_dim", "dom", "cod", "is_dagger", "time_step")

    def __init__(self, input_dim: int, output_dim: int):

        embedding_array = np.zeros((output_dim, input_dim), dtype=complex)

        if input_dim < output_dim:
            embedding_array[:input_dim, :input_dim] = np.eye(input_dim)
        else:
            embedding_array[:output_dim, :output_dim] = np.eye(output_dim)

        super().__init__(
            "Embedding",
            Dim(int(input_dim)),
            Dim(int(output_dim)),
            embedding_array.T,
        )
        self.input_dim, self.output_dim = int(input_dim), int(output_dim)

    def conjugate(self):
        return self

    def dagger(self) -> EmbeddingTensor:
        """
        The dagger of the embedding of ``i`` into ``o`` dimensions, i.e. the
        embedding of ``o`` into ``i``, its array the conjugate transpose.

        >>> f = EmbeddingTensor(2, 3)
        >>> assert f.dagger() == EmbeddingTensor(3, 2)
        >>> assert (f.dagger().array == f.array.conj().T).all()
        """
        return type(self)(self.output_dim, self.input_dim)


def dual_rail(n, internal_states=None):
    """
    Encode n qubits into 2n modes via the dual-rail encoding.
    """

    if internal_states is None:
        d = DualRail()
        for _ in range(n - 1):
            d @= DualRail()
    else:
        d = DualRail(internal_state=internal_states[0])
        for state in internal_states[1:]:
            d @= DualRail(internal_state=state)
    return d


def embedding_tensor(n, dim):
    """
    Obtain 2->dim embedding tensors on n wires.
    """
    d = EmbeddingTensor(2, dim)
    for _ in range(n - 1):
        d @= EmbeddingTensor(2, dim)
    return d


def truncation_tensor(
    input_dims: List[int], output_dims: List[int]
) -> tensor.Box:

    assert len(input_dims) == len(
        output_dims
    ), "input_dims and output_dims must have the same length"

    tensor = EmbeddingTensor(input_dims[0], output_dims[0])

    for i in zip(input_dims[1:], output_dims[1:]):

        tensor = tensor @ EmbeddingTensor(i[0], i[1])
    return tensor


@Diagram.extend
class Feedback(Box):
    """
    A feedback loop connecting the last `mem` outputs of `arg`
    back to its last `mem` inputs, one time step later.

    The delay is real but left unwritten: the memory of `arg` is not typed
    with :meth:`~discopy.feedback.Wire.delay`, so `arg` goes from `dom @ mem`
    to `cod @ mem` and the result from `dom` to `cod`. It is drawn as `arg`
    with a feedback loop and composes with any other diagram; its stream
    semantics is given by :meth:`Diagram.unroll`.

    A loop is therefore a delay line rather than a trace, and yanking
    fails: the feedback of a swap waits one time step instead of being the
    identity.

    >>> wait = Diagram.swap(mode, mode).feedback()
    >>> assert wait.unroll(1) != Diagram.id(mode ** 3)

    Parameters:
        arg : The diagram from `dom @ mem` to `cod @ mem` to feed back.
        dom : The domain of the result, `arg.dom[:-len(mem)]` by default.
        cod : The codomain of the result, `arg.cod[:-len(mem)]` by default.
        mem : The memory type fed back, `arg.cod[-1:]` by default.
        state : The boundary on the input memory, see :meth:`Diagram.unroll`.
        effect : The boundary on the output memory, see
            :meth:`Diagram.unroll`.

    Both boundaries are always defined: `None` is an input spelling, not a
    stored value, resolved by :meth:`default_state` and :meth:`default_effect`
    to the identity on `mem`, which leaves the wire open.

    Example
    -------
    The feedback of `CNOT >> SWAP` unrolls to a ladder of CNOT gates,
    here with the plus state as initial state and an open output memory:

    >>> from discopy.symmetric import Equation
    >>> from discopy.optyx.core.zx import Z, X
    >>> cnot = Z(1, 2) @ bit >> bit @ X(2, 1) @ Scalar(2 ** 0.5)
    >>> plus = Scalar(0.5 ** 0.5) @ Z(0, 1)
    >>> ladder = (cnot >> Diagram.swap(bit, bit)).feedback(state=plus)
    >>> Equation(ladder, ladder.unroll(2).simplify(), symbol="$\\\\mapsto$"
    ...     ).draw(doctest="docs/_static/optyx/cnot_ladder.svg")

    .. image:: /_static/optyx/cnot_ladder.svg
        :align: center
    """
    serialised_attrs = ("*args", "dom", "cod", "mem", "state", "effect")

    @classmethod
    def default_state(cls, mem) -> Diagram:
        """The identity on `mem`, i.e. an open input memory wire."""
        return Diagram.id(mem)

    @classmethod
    def default_effect(cls, mem) -> Diagram:
        """The identity on `mem`, i.e. an open output memory wire."""
        return Diagram.id(mem)

    def __init__(self, arg, dom=None, cod=None, mem=None,
                 state=None, effect=None):
        mem = arg.cod[-1:] if mem is None else mem
        dom = arg.dom[:len(arg.dom) - len(mem)] if dom is None else dom
        cod = arg.cod[:len(arg.cod) - len(mem)] if cod is None else cod
        if (arg.dom, arg.cod) != (dom @ mem, cod @ mem):
            raise AxiomError(
                f"{arg} is not a diagram from {dom @ mem} to {cod @ mem}")
        self.mem = mem
        self.state = self.default_state(mem) if state is None else state
        self.effect = self.default_effect(mem) if effect is None else effect
        if self.state.cod != mem:
            raise AxiomError(
                f"{self.state} is not a state on the memory {mem}")
        if self.effect.dom != mem:
            raise AxiomError(
                f"{self.effect} is not an effect on the memory {mem}")
        self.args = (arg, )
        Box.__init__(self, str(self), dom, cod, args=(arg, ),
                     method="feedback_operator")

    def __str__(self):
        args = "" if self.mem == self.arg.cod[-1:] else f"mem={self.mem}"
        for attr in ("state", "effect"):
            boundary = getattr(self, attr)
            if boundary != getattr(self, f"default_{attr}")(self.mem):
                prefix = ", " if args else ""
                args += f"{prefix}{attr}={boundary}"
        return f"({self.arg}).feedback({args})"

    def __repr__(self):
        args = f"{repr(self.arg)}, mem={repr(self.mem)}"
        for attr in ("state", "effect"):
            boundary = getattr(self, attr)
            if boundary != getattr(self, f"default_{attr}")(self.mem):
                args += f", {attr}={repr(boundary)}"
        return f"{type(self).__name__}({args})"

    def to_tree(self) -> dict:
        """ The tree of a feedback: its arg, boundary, memory and ends. """
        return {"factory": factory_name(type(self)), **{
            attr: getattr(self, attr).to_tree() for attr in (
                "arg", "dom", "cod", "mem", "state", "effect")}}

    @classmethod
    def from_tree(cls, tree: dict):
        arg, dom, cod, mem, state, effect = (
            from_tree(tree[attr]) for attr in (
                "arg", "dom", "cod", "mem", "state", "effect"))
        return cls(arg, dom=dom, cod=cod, mem=mem, state=state, effect=effect)

    def to_path(self, dtype: type = complex):
        """A feedback loop has no path matrix until unrolled."""
        raise ValueError(
            "A feedback loop has no path matrix: "
            "unroll the diagram before calling to_path.")

    def truncation(self, input_dims=None, output_dims=None):
        """A feedback loop has no truncation tensor until unrolled."""
        raise ValueError(
            "A feedback loop has no truncation tensor: "
            "unroll the diagram before calling to_tensor.")

    def determine_output_dimensions(self, input_dims=None):
        """A feedback loop has no output dimensions until unrolled."""
        raise ValueError(
            "A feedback loop has no output dimensions: "
            "unroll the diagram before propagating the photon budget.")

    def photon_number_transform(self, dims_in=None, dims_out=None):
        """A feedback loop transforms no photon numbers until unrolled."""
        raise ValueError(
            "A feedback loop transforms no photon numbers: "
            "unroll the diagram before building the tensor network.")

    def conjugate(self):
        return self.arg.conjugate().feedback(
            dom=self.dom, cod=self.cod, mem=self.mem,
            state=self.state.conjugate(), effect=self.effect.conjugate())

    def inflate(self, d):
        mem = Ty.tensor(
            *(o ** d if o.inside[0].name == "mode" else o for o in self.mem))
        return self.arg.inflate(d).feedback(
            mem=mem, state=self.state.inflate(d),
            effect=self.effect.inflate(d))

    def dagger(self):
        raise NotImplementedError(
            "The dagger of a feedback loop is not defined.")

    def delay(self, n_steps=1):
        """
        The feedback of the delayed diagram, its memory, state and effect
        delayed with it (next#747).

        >>> X = Bit(1)
        >>> loop = (Spider(1, 1, X) @ X >> Diagram.swap(X, X)).feedback()
        >>> assert loop.delay().dom == X.delay()
        >>> assert loop.delay().arg == loop.arg.delay()
        >>> assert loop.delay(2).delay(-2) == loop
        """
        return type(self)(*(x.delay(n_steps) for x in (
            self.arg, self.dom, self.cod, self.mem, self.state, self.effect)))

    def to_drawing(self):
        """
        The drawing of `arg` with its memory traced, with the `state` drawn
        as a box at the start of the memory wire and the `effect` as a box at
        its end, each where it is not the default, so that loops which unroll
        differently draw differently.

        >>> loop = lambda state: Diagram.swap(mode, mode).feedback(state=state)
        >>> from discopy.optyx.core.zw import Create
        >>> assert loop(Create(1)).to_drawing() != loop(None).to_drawing()
        """
        factory, mem = type(self.arg), self.mem
        start, end = (
            factory.id(mem)
            if boundary == getattr(self, f"default_{attr}")(mem)
            else factory.Box(str(boundary), mem, mem)
            for attr, boundary in (("state", self.state),
                                   ("effect", self.effect)))
        body = factory.id(self.dom) @ start >> self.arg\
            >> factory.id(self.cod) @ end
        return body.to_drawing().trace(len(mem))


@Diagram.extend
class Functor(frobenius.Functor):
    """
    A hypergraph functor is a compact functor that preserves spiders.

    Parameters:
        ob_map (Mapping[Ty, Ty]) :
            Map from atomic :class:`Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod : The codomain of the functor, a :class:`Diagram` subclass.
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Feedback):
            return self(other.arg).feedback(
                dom=self(other.dom), cod=self(other.cod), mem=self(other.mem),
                state=self(other.state), effect=self(other.effect))
        return super().__call__(other)


@Diagram.factory
class Hypergraph(hypergraph.Hypergraph, DaggerMonoidalCategory):
    """
    A hypergraph of optyx diagrams, whose spiders are those of the
    Frobenius structure each type names: the copy of the computational
    basis on a :class:`Bit`, that of the occupation numbers on a
    :class:`Mode`, which a :class:`Spider` with no phase is and whose
    evaluation it is. They fuse in the wiring, so that the laws of spiders,
    duals and traces hold on the nose. The other spiders of a bit, e.g.
    :class:`~discopy.optyx.core.zx.Z` and
    :class:`~discopy.optyx.core.zx.X`, and the Z boxes of
    :mod:`~discopy.optyx.core.zw` have a phase: they are boxes, equal to the
    structural spiders only once evaluated.

    >>> from discopy.optyx.core.zx import Z
    >>> swap = Diagram.swap(bit, bit)
    >>> assert Diagram.Equation(swap.trace(), Diagram.id(bit))
    >>> assert Diagram.Equation(
    ...     Spider(1, 2, bit) >> Spider(2, 1, bit), Diagram.id(bit))
    >>> assert not Diagram.Equation(Z(1, 2) >> Z(2, 1), Diagram.id(bit))

    Its functor is rigid, so that it maps a rotated box to the rotation of
    its image:

    >>> f, g = Box("f", bit, mode), Box("g", mode, bit)
    >>> assert Diagram.Equation((f >> g).r, g.r >> f.r)

    A :class:`Feedback` is a box of its own, as the functor is that of
    :mod:`~discopy.frobenius`, not :class:`Functor`, which maps it to a
    feedback with its boundaries.
    """
    functor = frobenius.Functor

    @classmethod
    def checked_params(cls) -> tuple:
        """
        Optyx diagrams only, the category this hypergraph encodes.

        >>> assert Diagram.Hypergraph.checked_params() == (Diagram, )
        """
        return (Diagram, )


bit = Bit(1)
mode = Mode(1)

Diagram.ob = Ty
Id = Diagram.id

Diagram.DualRail = compact.DualRail

for reason, laws in (
        (messages.OPTYX_FEEDBACK, ("joining", "vanishing", "delay_feedback")),
        (messages.OPTYX_STRING, ("str_transparency", "repr_transparency")),
        (messages.OPTYX_TREE, ("serialisation", )),
        (messages.OPTYX_FEEDFORWARD_DAGGER, ("generation", ))):
    for law in laws:
        setattr(Diagram, law, getattr(frobenius.Diagram, law).failing(reason))
for reason, law in (
        (messages.OPTYX_HYPERGRAPH_STRING, "str_transparency"),
        (messages.OPTYX_TREE, "serialisation")):
    setattr(Hypergraph, law, getattr(
        hypergraph.Hypergraph, law).failing(reason))


export(__name__)
