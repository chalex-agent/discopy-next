# -*- coding: utf-8 -*-

"""
The free feedback category, i.e. diagrams with delayed feedback loops, and
the free traced category as the case where the loop is not delayed.

We follow the definition of :cite:t:`DiLavoreEtAl22`, whose head and tail of
streams live in :mod:`~discopy.dataflow`.
A traced category is a feedback category whose delay is the identity: the
wires of a feedback diagram carry a time step, and a :class:`Trace` is a
:class:`Feedback` whose memory is not delayed.

This package is the monoidal level, :mod:`~discopy.feedback.cat` the free
category with a delay and no tensor, and its other submodules the levels of
the hierarchy with feedback, each subclassing the ordinary module of the same
name: :mod:`~discopy.feedback.balanced`, :mod:`~discopy.feedback.symmetric`
for the usual notion of trace, :mod:`~discopy.feedback.markov` for the syntax
of streams, :mod:`~discopy.feedback.comarkov` and the package
:mod:`~discopy.feedback.closed`. The ordinary modules are not feedback
categories, except :mod:`~discopy.pivotal` and the levels below it, whose
wires still carry a time step. Note that these diagrams are planar, so that
e.g. pivotal diagrams are traced in this sense. See :mod:`~discopy.stream` for
the interpretation of streams, the main example of a feedback category.

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    cat
    balanced
    symmetric
    markov
    comarkov
    closed

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Nat
    Layer
    Diagram
    Box
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor
    TermBase
    Variable
    Constant
    Application
    Kappa
    Let
    Tuple
    TraceTerm
    FeedbackTerm

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        structural_boxes
        wait

Axioms
------
A feedback category is a monoidal category with a monoidal endofunctor
:meth:`Diagram.delay`, shortened to `.d` and a method :meth:`Diagram.feedback`
of the following shape:

>>> x, y, m = map(Ty, "xym")
>>> f = Box('f', x @ m.delay(), y @ m)
>>> Equation(f, f.feedback(), symbol="$\\\\mapsto$").draw(
...     doctest="docs/_static/feedback/feedback-operator.svg")

.. image:: /_static/feedback/feedback-operator.svg
    :align: center

The :class:`Trace` is a right trace by default:

>>> z = Ty('z')
>>> g = Box("g", x @ z, y @ z)
>>> assert g.trace() == g.feedback() == g.feedback(mem=z) == Trace(g)
>>> assert str(g.trace()) == "Trace(g)"
>>> Equation(g, g.trace(), symbol="$\\\\mapsto$").draw(
...     doctest='docs/_static/traced/right-trace.svg')

.. image:: /_static/traced/right-trace.svg
    :align: center

and a left trace with ``left=True``:

>>> h = Box("h", z @ x, z @ y)
>>> Equation(h, h.trace(left=True), symbol="$\\\\mapsto$").draw(
...     doctest='docs/_static/traced/left-trace.svg')

.. image:: /_static/traced/left-trace.svg
    :align: center

The laws are stated once on :class:`~discopy.abc.FeedbackCategory`, those of
a traced category being the same laws with the delay the identity, plus
yanking from :class:`~discopy.abc.TracedCategory`. Under each law, feedback
comes first, checked on the nose where it can be and otherwise drawn and
checked up to a functor into streams, then the trace on symmetric diagrams,
checked on the nose for vanishing and joining and otherwise with
:class:`~discopy.feedback.symmetric.Equation`, i.e. up to hypergraph
isomorphism: equality of planar traced diagrams is not implemented.

>>> from discopy import stream
>>> from discopy.feedback import symmetric
>>> F0 = Functor(
...     lambda x: stream.Ty.sequence(x.generator.name), cod=stream.Stream)
>>> F = Functor(
...     F0, lambda f: stream.Stream.sequence(f.name, F0(f.dom), F0(f.cod)),
...     cod=stream.Stream)
>>> all_eq = lambda xs: len(set(xs)) == 1
>>> eq_up_to_F = lambda *fs, n=2: all_eq(F(f).unroll(n).now for f in fs)

>>> s = symmetric.Ty('s')
>>> t, k = symmetric.Box('t', s @ s, s @ s), symmetric.Box('k', s, s)

Vanishing
=========
Feeding back the unit does nothing.

>>> assert Box('f', x, y).feedback(mem=Ty()) == Box('f', x, y)
>>> assert t.trace(n=0) == t == t.trace(n=0, left=True)

Joining
=======
Feeding back a tensor is feeding back its factors in turn.

>>> f = Box('f', x @ (m @ m).delay(), y @ m @ m)
>>> assert f.feedback(mem=m @ m) == f.feedback().feedback()
>>> assert t.trace(n=2) == t.trace().trace()
>>> assert t.trace(n=2, left=True) == t.trace(left=True).trace(left=True)

Strength
========
Feedback commutes with tensoring a morphism on the side, also called
superposing.

>>> f, g = Box('f', x @ m.delay(), y @ m), Box('g', x, y)
>>> strength = Equation(g @ f.feedback(), (g @ f).feedback())
>>> assert eq_up_to_F(*strength.terms)
>>> strength.draw(
...     doctest='docs/_static/feedback/strength.svg', wire_labels=False)

.. image:: /_static/feedback/strength.svg
    :align: center

>>> assert symmetric.Equation((s @ t).trace(), s @ t.trace())
>>> assert symmetric.Equation(
...     (t @ s).trace(left=True), t.trace(left=True) @ s)

Tightening
==========
Feedback is natural in its domain and its codomain.

>>> tightening_left = symmetric.Equation(
...     (s @ k >> t >> s @ k).trace(left=True),
...     k >> t.trace(left=True) >> k)
>>> tightening_left.draw(
...     doctest='docs/_static/traced/tightening-left.svg', wire_labels=False)

.. image:: /_static/traced/tightening-left.svg
    :align: center

>>> tightening_right = symmetric.Equation(
...     (k @ s >> t >> k @ s).trace(),
...     k >> t.trace() >> k)
>>> tightening_right.draw(
...     doctest='docs/_static/traced/tightening-right.svg',
...     wire_labels=False)

.. image:: /_static/traced/tightening-right.svg
    :align: center

>>> assert tightening_left and tightening_right

Sliding
=======
A morphism on the memory slides along the feedback, delayed. For feedback,
this can only be checked up to extensional equivalence of streams.

>>> n = Ty("n")
>>> h = Box('h', m, n)  # assume h is an isomorphism
>>> f = Box('f', x @ n.d, y @ m)
>>> sliding = Equation((f >> y @ h).feedback(), (x @ h.d >> f).feedback())
>>> sliding.draw(
...     doctest='docs/_static/feedback/sliding.svg', wire_labels=False)

.. image:: /_static/feedback/sliding.svg
    :align: center

>>> LHS, RHS = sliding.terms
>>> assert F(LHS).unroll(2).now.dom == stream.symmetric.Ty("x0", "x1", "x2")
>>> eq = Equation(*map(lambda f: F(f).unroll(2).now, sliding.terms),
...     symbol="$\\\\sim$").draw(
...         doctest='docs/_static/feedback/slide-unroll.svg')
>>> assert symmetric.Equation(
...     F(LHS).unroll(2).now,
...     F(RHS).unroll(2).now
...         >> F(y).unroll(2).now @ F(h).later.later.now)

.. image:: /_static/feedback/slide-unroll.svg
    :align: center

For a trace, the delay is the identity and the morphism slides without
delay, up to the hypergraph isomorphism of
:class:`~discopy.feedback.symmetric.Equation`:

>>> sliding_left = symmetric.Equation(
...     (t >> k @ s).trace(left=True),
...     (k @ s >> t).trace(left=True))
>>> sliding_left.draw(
...     doctest='docs/_static/traced/sliding-left.svg', wire_labels=False)

.. image:: /_static/traced/sliding-left.svg
    :align: center

>>> sliding_right = symmetric.Equation(
...     (t >> s @ k).trace(),
...     (s @ k >> t).trace())
>>> sliding_right.draw(
...     doctest='docs/_static/traced/sliding-right.svg', wire_labels=False)

.. image:: /_static/traced/sliding-right.svg
    :align: center

>>> assert sliding_left and sliding_right

Yanking
=======
The one law of a traced category on top of feedback: the trace of the swap
of an object with itself is its identity.

>>> yanking = symmetric.Equation(
...     symmetric.Swap(s, s).trace(left=True),
...     symmetric.Id(s),
...     symmetric.Swap(s, s).trace())
>>> yanking.draw(
...     doctest='docs/_static/traced/yanking.svg',
...     wire_labels=False, figsize=(4, 1))

.. image:: /_static/traced/yanking.svg
    :align: center

>>> assert yanking
"""

from __future__ import annotations

from copy import copy
from collections.abc import Callable, Mapping, Sequence
from inspect import signature
from itertools import permutations
from typing import ClassVar, Self

from discopy import monoidal, cmap, hypergraph, messages
from discopy.abc import (
    DaggerCategory, DelayCategory, FeedbackCategory, MonoidalCategory,
    SymmetricCategory, TracedCategory)
from discopy.config import BOX_DRAWING_ATTRIBUTES
from discopy.monoidal import (  # noqa: F401  pylint: disable=unused-import
    Equation, let)
from discopy.cat import kappa_calculus
from discopy.utils import (
    deprecated_alias,
    factory, factory_name, assert_isinstance, AxiomError, from_tree,
    subclass,
)


def str_delayed(time_step: int | None):
    if not time_step:
        return ""
    return time_step * ".d" if time_step <= 3 else f".delay({time_step})"


class Wire(monoidal.Wire):
    """
    A feedback object is an object with a `time_step`.

    The time step is a keyword, so that a wire of a level below, e.g. a
    :class:`~discopy.pivotal.Wire`, passes its own arguments through.

    Parameters:
        name : The name of the object.
        time_step : The number of times the object has been delayed.

    Example
    -------
    >>> from discopy import feedback
    >>> x = Wire('x')
    >>> assert x.delay().time_step == 1 and x.delay().reset() == x
    >>> assert eval(repr(x.delay(2))) == x.delay(2)
    """
    time_step = 0

    def __init__(self, name: str, *args, time_step: int = 0, **params):
        assert_isinstance(time_step, int)
        if time_step < 0:
            raise NotImplementedError
        super().__init__(name, *args, **params)
        self.time_step = time_step

    def __setstate__(self, state):
        state.setdefault('time_step', 0)
        super().__setstate__(state)

    def delay(self, n_steps=1) -> Wire:
        """ The delay of a feedback object. """
        if self.time_step + n_steps < 0:
            raise NotImplementedError
        result = copy(self)
        result.time_step = self.time_step + n_steps
        return result

    def reset(self) -> Wire:
        """ Reset an object to time step zero, used in :class:`Functor`. """
        return self.delay(-self.time_step)

    def dagger(self) -> Wire:
        result = super().dagger()
        result.time_step = self.time_step
        return result

    def __eq__(self, other):
        return super().__eq__(other) and self.time_step == other.time_step

    def __hash__(self):
        return hash((super().__hash__(), self.time_step))

    def repr_time_step(self) -> str:
        """ The keyword arguments of the time step, as :meth:`__repr__` reads
        them. """
        return f", time_step={self.time_step}" if self.time_step else ""

    def __repr__(self):
        return monoidal.Wire.__repr__(self)[:-1] + self.repr_time_step() + ")"

    def __str__(self):
        return super().__str__() + str_delayed(self.time_step)

    def to_tree(self):
        tree = super().to_tree()
        if self.time_step:
            tree['time_step'] = self.time_step
        return tree

    @classmethod
    def from_tree(cls, tree):
        result = super().from_tree(tree)
        result.time_step = tree.get('time_step', 0)
        return result

    @property
    def d(self):
        """ Syntactic sugar for meth:`delay`. """
        return self.delay()


@factory
class Ty(monoidal.Ty):
    """ A feedback type is a monoidal type with a `delay`. """
    generator_factory = Wire

    def delay(self, n_steps=1):
        """ The delay of a feedback type by `n_steps`. """
        return self.factory(*(x.delay(n_steps) for x in self.inside))

    d = Wire.d

    def trace(self, function: Callable) -> TraceTerm:
        """
        The :class:`TraceTerm` of a Python function, from a variable for
        each wire of the type, named after its parameters, to a body whose
        last outputs are fed back into them.

        Parameters:
            function : The function from the variables to the body.

        Example
        -------
        >>> x, u = Ty('x'), Ty('u')
        >>> f = Constant(Box('f', x @ u, x @ u))
        >>> term = x(lambda a: u.trace(lambda w: f(a, w)))
        >>> print(term)
        x(lambda a: u.trace(lambda w: f(a, w)))
        """
        binder = self.term_factory.kappa_factory.from_callable(self)(function)
        return self.term_factory.trace_factory(binder.variables, binder.body)

    def feedback(self, function: Callable, dom: Ty | None = None):
        """
        The :class:`FeedbackTerm` of a Python function, from a variable for
        each wire of ``dom`` and one for each wire of this type delayed, the
        state, last, to a body whose last outputs are the next state.

        Parameters:
            function : The function from the variables to the body.
            dom : The type of the inputs, the types of the arguments the result
                is applied to when there are inputs and no ``dom``.

        Example
        -------
        >>> x, s = Ty('x'), Ty('s')
        >>> f = Constant(Box('f', x @ s.d, x @ s))
        >>> term = x(lambda a: s.feedback(lambda b, t: f(b, t))(a))
        >>> print(term)
        x(lambda a: s.feedback(lambda b, t: f(b, t), dom=x)(a))
        """
        factory = self.term_factory
        names = list(signature(function).parameters)
        if dom is None and len(names) > len(self):
            return lambda *arguments: self.feedback(function, self[:0].tensor(
                *(argument.cod for argument in arguments)))(*arguments)
        dom = self[:0] if dom is None else dom
        wires = factory.wires(dom @ self.delay())
        if len(names) != len(wires):
            raise ValueError(
                f"Expected {len(wires)} variables, got {len(names)}")
        variables = tuple(map(factory.variable_factory, names, wires))
        n = len(dom)
        return factory.feedback_factory(
            variables[:n], variables[n:],
            factory.from_python(function(*variables)))


@factory
class Nat(monoidal.Nat, Ty):
    """
    A feedback ``Nat`` is a natural number ``n`` seen as a feedback type of
    length ``n``, i.e. the objects of a PRO below feedback. Its generator
    has no time step, so it has no delay.

    Parameters
    ----------
    n : int
        The natural number.
    """


Ty.nat_factory = Nat


class Layer(monoidal.Layer):
    """ A feedback layer is a monoidal layer with a `delay` method. """
    def delay(self, n_steps=1):
        """ The delay of each box and type in the layer. """
        return type(self)(*(x.delay(n_steps) for x in self.boxes_or_types),
                          normalise=False)


@factory
class Diagram(monoidal.Diagram, TracedCategory):
    """
    A feedback diagram is a monoidal diagram with a :meth:`delay` endofunctor
    and a :meth:`feedback` operator, building :class:`Feedback` boxes over a
    delayed memory and :class:`Trace` boxes over an undelayed one.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    ob = Ty
    layer_factory = Layer

    box_factory: ClassVar[type["Box"]]
    functor_factory: ClassVar[type["Functor"]]
    feedback_factory: ClassVar[type["Feedback"]]
    trace_factory: ClassVar[type["Trace"]]
    wait_factory: ClassVar[type["Wait"]]

    yanking = TracedCategory.yanking.inapplicable(
        messages.PLANAR_YANKING)

    def delay(self, n_steps=1):
        """ The delay of a feedback diagram. """
        dom, cod = self.dom.delay(n_steps), self.cod.delay(n_steps)
        inside = tuple(box.delay(n_steps) for box in self.inside)
        return type(self)(inside, dom, cod, _scan=False)

    def feedback(self, n=None, left=False, *, dom=None, cod=None, mem=None):
        """
        Feed a memory ``mem`` back, one wire at a time, the last first or the
        first when ``left``: through :attr:`trace_factory` when the wire fed
        back is the memory itself and :attr:`feedback_factory` when it is its
        delay. The keyword form ``dom``, ``cod``, ``mem`` is primary, the
        positional ``n`` its fallback, see
        :meth:`~discopy.abc.FeedbackCategory.split_memory`.

        >>> x, y = Ty('x'), Ty('y')
        >>> f = Box('f', x @ (x @ y).delay(), x @ x @ y)
        >>> fb = f.feedback(dom=x, cod=x, mem=x @ y)
        >>> assert fb == f.feedback(mem=y).feedback(mem=x) == f.feedback(2)
        >>> assert (fb.dom, fb.cod) == (x, x)
        """
        dom, cod, mem = self.split_memory(
            n, left, dom=dom, cod=cod, mem=mem)
        size = len(mem)
        fed = self.dom[:size] if left else self.dom[len(self.dom) - size:]
        if size == 0:
            return self
        if size > 1 and left:
            return self.feedback(
                dom=fed[1:] @ dom, cod=mem[1:] @ cod, mem=mem[:1], left=True
            ).feedback(dom=dom, cod=cod, mem=mem[1:], left=True)
        if size > 1:
            return self.feedback(
                dom=dom @ fed[:-1], cod=cod @ mem[:-1], mem=mem[-1:]
            ).feedback(dom=dom, cod=cod, mem=mem[:-1])
        if fed == mem or not isinstance(mem, Ty):
            if (self.dom, self.cod) != ((fed @ dom, mem @ cod) if left
                                        else (dom @ fed, cod @ mem)):
                raise AxiomError(messages.NOT_TRACEABLE.format(self, mem))
            return self.trace_factory(self, left)
        return self.feedback_factory(
            self, dom=dom, cod=cod, mem=mem, left=left)

    def trace(self, n=None, left=False, *, dom=None, cod=None, mem=None):
        """
        The :meth:`feedback` of a memory that is not delayed, in either form.

        Parameters:
            n : The number of output wires to feedback into inputs.
            left : Whether to trace the wires on the left or right.
            dom : The domain of the trace.
            cod : The codomain of the trace.
            mem : The memory to trace over.

        Example
        -------
        >>> from discopy.monoidal import Equation as Eq
        >>> x = Ty('x')
        >>> f = Box('f', x @ x, x @ x)
        >>> LHS, RHS = f.trace(left=True), f.trace(left=False)
        >>> Eq(Eq(LHS, f, symbol="$\\\\mapsfrom$"),
        ...     RHS, symbol="$\\\\mapsto$").draw(
        ...         doctest="docs/_static/traced/trace.svg")

        .. image:: /_static/traced/trace.svg
        """
        dom, cod, mem = self.split_memory(
            n, left, dom=dom, cod=cod, mem=mem)
        fed = self.dom[:len(mem)] if left\
            else self.dom[len(self.dom) - len(mem):]
        if fed != mem:
            raise AxiomError(messages.NOT_TRACEABLE.format(fed, mem))
        return self.feedback(dom=dom, cod=cod, mem=mem, left=left)

    @property
    def time_step(self) -> int | None:
        """
        The time step of a diagram is defined only if it is in fact a box.

        This is used for checking equality between boxes and diagrams.

        Example
        -------
        >>> f = Box('f', 'x', 'y')
        >>> assert f.delay(42).time_step == 42
        """
        if len(self) != 1 or self != self.boxes[0]:
            raise ValueError
        return self.boxes[0].time_step

    @classmethod
    def wait(cls, dom: Ty) -> Diagram:
        """
        The primitive :class:`Wait` on a type, drawn as a small loop, or the
        wait of the abstract category when the primitive is not a diagram
        of this one, e.g. a tensor diagram, whose delay is the identity. The
        wait on the unit is its identity, as the feedback of its swap is.

        >>> assert Diagram.wait(Ty()) == Diagram.id()
        """
        if not dom:
            return cls.id(dom)
        if not issubclass(cls.wait_factory, cls):
            return super().wait(dom)
        return cls.wait_factory(dom)

    def to_drawing(self):
        return monoidal.Diagram.to_drawing(self, functor_factory=Functor)

    d = Wire.d

    trace_naturality_left = TracedCategory.trace_naturality_left.failing(
        messages.NO_PLANAR_NORMAL_FORM)
    trace_naturality_right = TracedCategory.trace_naturality_right.failing(
        messages.NO_PLANAR_NORMAL_FORM)
    trace_dinaturality_left = TracedCategory.trace_dinaturality_left.failing(
        messages.NO_PLANAR_NORMAL_FORM)
    trace_dinaturality_right = TracedCategory.trace_dinaturality_right.failing(
        messages.NO_PLANAR_NORMAL_FORM)
    trace_superposing_left = TracedCategory.trace_superposing_left.failing(
        messages.NO_PLANAR_NORMAL_FORM)
    trace_superposing_right = TracedCategory.trace_superposing_right.failing(
        messages.NO_PLANAR_NORMAL_FORM)
    dagger_involution_traced = DaggerCategory.dagger_involution.weaken(
        within=MonoidalCategory)
    dagger_contravariance_traced = DaggerCategory.dagger_contravariance\
        .weaken(within=MonoidalCategory)
    tightening = FeedbackCategory.tightening.failing(
        messages.FREE_FEEDBACK)
    sliding = FeedbackCategory.sliding.failing(
        messages.FREE_FEEDBACK)
    strength = FeedbackCategory.strength.failing(
        messages.FREE_FEEDBACK)
    wait_naturality = DelayCategory.wait_naturality.failing(
        messages.FREE_WAIT)


class Box(monoidal.Box, Diagram):
    """
    A feedback box is a monoidal box in a feedback diagram.

    Parameters:
        name (str) : The name of the box.
        dom (monoidal.Ty) : The domain of the box, i.e. its input.
        cod (monoidal.Ty) : The codomain of the box, i.e. its output.
        time_step (int) : The number of times the box has been delayed, as
            :attr:`time_step` reads it, ``None`` for a structural box.

    A boundary with a wire below the box's ``time_step`` is read as the
    boundary of the box at time step zero, so it is delayed, as in
    :meth:`from_args`, given by position, by keyword or as a string:

    >>> x, y = Ty('x'), Ty('y')
    >>> f = Box('f', x, y, time_step=1)
    >>> assert f == Box('f', x, y).delay() and f.reset() == Box('f', x, y)
    >>> assert Box('f', dom=x, cod=y, time_step=1) == f
    """
    serialised_attrs = monoidal.Box.serialised_attrs + ("time_step", )

    _time_step = 0

    @property
    def time_step(self) -> int | None:
        """
        The number of times a box has been delayed, ``None`` for a structural
        box, e.g. a copy, a swap, a merge or a permutation: it has no time
        step of its own, its wires carry it, see :meth:`delay`.

        Example
        -------
        >>> x = markov.Ty('x')
        >>> assert Box('f', x, x).delay(42).time_step == 42
        >>> copy = markov.Copy(x).delay(42)
        >>> assert copy.time_step is None and copy.dom == x.delay(42)
        """
        return None if hasattr(self, "__getnewargs__") else self._time_step

    def __init__(self, *args, time_step: int = 0, **params):
        self._time_step = time_step
        if time_step:
            def delayed(x):
                x = self.cast_ob(x)
                return x.delay(time_step) if any(
                    getattr(wire, "time_step", time_step) < time_step
                    for wire in x.inside) else x
            args = tuple(
                delayed(x) if i in (1, 2) else x for i, x in enumerate(args))
            params = {key: delayed(x) if key in ("dom", "cod") else x
                      for key, x in params.items()}
        super().__init__(*args, **params)

    @time_step.setter
    def time_step(self, value: int):
        self._time_step = value

    def to_drawing(self):
        result = super().to_drawing()
        if self.args:
            return result
        if result.box.drawing_name:
            result.box.drawing_name += str_delayed(self.time_step)
        return result

    def delay(self, n_steps=1):
        """
        The delay of a box: a box of a category whose objects are not made of
        wires, e.g. a tensor box over dimensions, is its own delay, as its
        objects are; a structural box, one whose ``__getnewargs__`` gives the
        arguments it is built from, e.g. a swap, a copy or a controlled gate,
        is built from their delays, those of its types and its diagrams; any
        other box from its delayed boundary, one more time step on, drawn as
        it is, e.g. a box with args, which stay as they are inside. A
        :class:`Sum` is the sum of the delays of its terms.

        Parameters:
            n_steps : The number of time steps to delay.
        """
        if not issubclass(self.ob.generator_factory, monoidal.Wire):
            return self
        arguments = getattr(self, "__getnewargs__", None)
        if arguments is not None:
            return type(self)(*(
                x.delay(n_steps) if isinstance(x, (Ty, Diagram)) else x
                for x in arguments()))
        box = self.rebuild(
            dom=self.dom.delay(n_steps), cod=self.cod.delay(n_steps),
            time_step=self.time_step + n_steps)
        vars(box).update(
            (attr, value) for attr, value in vars(self).items()
            if attr in BOX_DRAWING_ATTRIBUTES)
        return box

    def reset(self):
        """
        Reset a box to time step zero, used in :class:`Functor`: a structural
        box has no time step of its own to reset, it stays as it is.

        Example
        -------
        >>> from discopy.feedback.markov import Copy
        >>> x = Ty('x')
        >>> assert Box('f', x, x).delay(3).reset() == Box('f', x, x)
        >>> assert Copy(x).delay(3).reset() == Copy(x.delay(3))
        """
        if self.time_step is None:
            return self
        return self.delay(-self.time_step)

    def atoms(self) -> list:
        """
        The atoms of a box, each at time step zero, which the string of a
        delayed box delays, e.g. ``f.d``.

        >>> x = Ty('x')
        >>> assert Box('f', x, x).delay().atoms() == [Box('f', x, x), x, x]
        """
        return [atom.reset() if isinstance(atom, Box) and atom.time_step
                else atom for atom in super().atoms()]

    @classmethod
    def from_args(cls, *args: Diagram, dom: Ty | None = None,
                  cod: Ty | None = None, time_step: int = 0,
                  **params) -> Self:
        """
        The box with some ``args``, its boundary that of its args delayed
        ``time_step`` times unless given: a box with args delays as a box
        does, its args stay as they are inside.

        Example
        -------
        >>> x, y = Ty('x'), Ty('y')
        >>> f = Box('f', x, y)
        >>> bubble = f.bubble().delay()
        >>> assert bubble.args == (f, )
        >>> assert (bubble.dom, bubble.cod) == (x.d, y.d)
        >>> assert bubble.time_step == 1 and bubble.reset() == f.bubble()
        >>> assert bubble == f.bubble(time_step=1) != f.delay().bubble()
        >>> print(bubble)
        (f).bubble().d
        """
        boundary = [
            given if given is not None
            else cls.common(args, attr).delay(time_step) if time_step
            else cls.common(args, attr)
            for attr, given in [("dom", dom), ("cod", cod)]]
        return super().from_args(
            *args, dom=boundary[0], cod=boundary[1], time_step=time_step,
            **params)

    def __str__(self):
        if self.args and self.time_step:
            return str(self.reset()) + str_delayed(self.time_step)
        return super().__str__() + str_delayed(self.time_step)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        time_step = f", time_step={self.time_step}" if self.time_step else ""
        return super().__repr__()[:-1] + time_step + ")"

    def to_tree(self) -> dict:
        """
        Serialise a feedback box, with the number of times it was delayed.

        >>> from discopy.utils import dumps, loads
        >>> f = Box('f', Ty('x'), Ty('y')).delay()
        >>> assert loads(dumps(f)) == f

        A delayed box with args is serialised as at time step zero, with its
        time step, since its args are not delayed.

        >>> bubble = Box('f', Ty('x'), Ty('y')).bubble().delay(2)
        >>> assert loads(dumps(bubble)) == bubble
        """
        if self.args and self.time_step:
            return self.reset().to_tree() | {'time_step': self.time_step}
        tree = super().to_tree()
        if self.time_step:
            tree['time_step'] = self.time_step
        return tree

    @classmethod
    def from_tree(cls, tree: dict) -> Box:
        if 'args' in tree and tree.get('time_step'):
            reset = {k: v for k, v in tree.items() if k != 'time_step'}
            return cls.from_tree(reset).delay(tree['time_step'])
        result = super().from_tree(tree)
        result._time_step = tree.get(  # pylint: disable=protected-access
            'time_step', 0)
        return result  # ty: ignore[invalid-return-type]

    def setoid(self):
        return super().setoid() + (self.time_step, )


class Feedback(Box):
    """
    Feedback is a bubble that takes a diagram from `dom @ mem.delay()` to
    `cod @ mem`, or from `mem.delay() @ dom` to `mem @ cod` when `left`, and
    returns a box from `dom` to `cod`.

    Parameters:
        arg : The diagram to feed back.
        dom : The domain of the feedback.
        cod : The codomain of the feedback.
        mem : The memory to feed back, the last wire of `arg.cod` by default.
        left : Whether to feed back on the left rather than the right.

    Examples
    --------
    >>> x, y, z = map(Ty, "xyz")
    >>> f = Box('f', x @ y.delay(), z @ y)
    >>> fb = f.feedback()
    >>> Equation(f, fb, symbol="$\\\\mapsto$").draw(
    ...     doctest="docs/_static/feedback/feedback-bubble.svg")

    .. image:: /_static/feedback/feedback-bubble.svg
        :align: center

    >>> from discopy import feedback
    >>> assert str(fb) == "Feedback(f)" and eval(repr(fb)) == fb
    """
    serialised_attrs = ("*args", "dom", "cod", "mem", "left")

    def __init__(self, arg: Diagram, dom=None, cod=None, mem=None, left=False):
        assert_isinstance(arg, self.ar)
        dom, cod, mem = arg.split_memory(
            left=left, dom=dom, cod=cod, mem=mem)
        expected = self.arg_boundary(dom, cod, mem, left)
        if (arg.dom, arg.cod) != expected:
            raise AxiomError(messages.NOT_FEEDBACK.format(mem, arg, expected))
        self.mem, self.left = mem, left
        name = f"{type(self).__name__}({arg}"\
            + ("" if len(mem) == 1 else f", mem={mem}")\
            + (", left=True" if left else "") + ")"
        monoidal.Box.__init__(self, name, dom, cod, args=(arg, ))

    @staticmethod
    def fed_back(mem: Ty) -> Ty:
        """ The input fed back for a memory ``mem``, its delay. """
        return mem.delay()

    @classmethod
    def arg_boundary(cls, dom: Ty, cod: Ty, mem: Ty, left: bool
                     ) -> tuple[Ty, Ty]:
        """
        The domain and codomain of the argument of a feedback from ``dom`` to
        ``cod`` over the memory ``mem``, on the left when ``left``.
        """
        fed = cls.fed_back(mem)
        return (fed @ dom, mem @ cod) if left else (dom @ fed, cod @ mem)

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the feedback of a free box over an atomic memory, on
        either side, the trace of one for a :class:`Trace`.

        Parameters:
            types : The strategy to draw the types from, the memory one of
                them with one wire, see :meth:`atomic_strategy`.
        """
        from hypothesis import strategies as st

        types = cls.ob.strategy() if types is None else types

        def feedbacks(args):
            mem, dom, cod, left = args
            arg_dom, arg_cod = cls.arg_boundary(dom, cod, mem, left)
            return cls.ar.box_factory.strategy(
                types=types, dom=arg_dom, cod=arg_cod).map(
                    lambda arg: cls(arg, mem=mem, left=left))

        return st.tuples(
            cls.atomic_strategy(types), types, types, st.booleans()
        ).flatmap(feedbacks)

    def delay(self, n_steps=1):
        return type(self)(self.arg.delay(n_steps), mem=self.mem.delay(n_steps),
                          left=self.left)

    def __str__(self):
        return self.name

    def __repr__(self):
        mem = "" if len(self.mem) == 1 else f", mem={self.mem!r}"
        left = ", left=True" if self.left else ""
        return factory_name(type(self)) + f"({self.arg!r}{mem}{left})"

    def to_tree(self) -> dict:
        """
        Serialise a feedback by its argument, its memory and its side.

        >>> from discopy.utils import dumps, loads
        >>> x, y = Ty('x'), Ty('y')
        >>> fb = Box('f', x @ (x @ y).delay(), x @ x @ y).feedback(mem=x @ y)
        >>> assert loads(dumps(fb)) == fb
        """
        tree = {'factory': factory_name(type(self)),
                'arg': self.arg.to_tree(), 'dom': self.dom.to_tree(),
                'cod': self.cod.to_tree(), 'mem': self.mem.to_tree()}
        if self.left:
            tree['left'] = True
        return tree

    @classmethod
    def from_tree(cls, tree: dict) -> Feedback:
        arg, dom, cod, mem = (
            from_tree(tree[key]) if key in tree else None
            for key in ('arg', 'dom', 'cod', 'mem'))
        return cls(
            arg,  # ty: ignore[invalid-argument-type]
            dom=dom, cod=cod, mem=mem, left='left' in tree)

    def dagger(self):
        """
        The dagger of a feedback is the :class:`Feedforward` of the dagger of
        its argument, which goes from ``cod @ mem`` to ``dom @ mem.delay()``.

        >>> x = Ty('x')
        >>> fb = Box('f', x @ x.delay(), x @ x).feedback()
        >>> assert isinstance(fb.dagger(), Feedforward)
        >>> assert fb.dagger().dagger() == fb
        """
        return self.ar.feedforward_factory(
            self.arg.dagger(), mem=self.mem, left=self.left)

    def rotate(self, left=False):
        """
        A feedback has no rotation, only a :class:`Trace` does: the half-turn
        of a delayed feedback would feed its memory forward in time.
        """
        raise AxiomError(messages.FEEDBACK_HAS_NO_ROTATION)

    def to_drawing(self):
        return self.arg.to_drawing().trace(len(self.mem), left=self.left)


class Feedforward(Box):
    """
    Feedforward is the dual of :class:`Feedback`, the bubble a feedback's
    dagger draws: it takes a diagram from `dom @ mem` to `cod @ mem.delay()`,
    or from `mem @ dom` to `mem.delay() @ cod` when `left`, and returns a box
    from `dom` to `cod`.

    Parameters:
        arg : The diagram to feed forward.
        dom : The domain of the feedforward.
        cod : The codomain of the feedforward.
        mem : The memory to feed forward, the last wire of `arg.dom` by
            default.
        left : Whether to feed forward on the left rather than the right.

    Example
    -------
    >>> from discopy import feedback
    >>> x, y, z = map(Ty, "xyz")
    >>> f = Box('f', z @ y, x @ y.delay())
    >>> ff = Feedforward(f)
    >>> assert (ff.dom, ff.cod, ff.mem) == (z, x, y)
    >>> assert str(ff) == "Feedforward(f)" and eval(repr(ff)) == ff
    >>> assert ff.dagger() == f.dagger().feedback()
    >>> assert ff.dagger().dagger() == ff
    """
    serialised_attrs = Feedback.serialised_attrs
    mem: Ty
    left: bool

    # pylint: disable-next=super-init-not-called  # Feedback's calls them
    def __init__(self, arg: Diagram, dom=None, cod=None, mem=None, left=False):
        assert_isinstance(arg, self.ar)
        if mem is None:
            mem = arg.dom[:1] if left else arg.dom[-1:]
        # pylint: disable-next=non-parent-init-called  # the dual's boundary
        Feedback.__init__(
            self,  # ty: ignore[invalid-argument-type]
            arg, dom, cod, mem, left)

    fed_back = staticmethod(Feedback.fed_back)

    @classmethod
    def arg_boundary(cls, dom: Ty, cod: Ty, mem: Ty, left: bool
                     ) -> tuple[Ty, Ty]:
        """
        The domain and codomain of the argument of a feedforward, those of
        the argument of the feedback from ``cod`` to ``dom`` swapped.
        """
        return Feedback.arg_boundary.__func__(
            cls,  # ty: ignore[invalid-argument-type]
            cod, dom, mem, left)[::-1]

    strategy = classmethod(Feedback.strategy.__func__)
    delay = Feedback.delay
    __str__, __repr__ = Feedback.__str__, Feedback.__repr__
    to_tree = Feedback.to_tree
    from_tree = classmethod(Feedback.from_tree.__func__)
    to_drawing = Feedback.to_drawing

    def dagger(self):
        """ The dagger of a feedforward, the :class:`Feedback` it dualises. """
        return self.ar.feedback_factory(
            self.arg.dagger(), mem=self.mem, left=self.left)

    def rotate(self, left=False):
        """ A feedforward has no rotation, as a :class:`Feedback` has none. """
        raise AxiomError(messages.FEEDBACK_HAS_NO_ROTATION)


class Trace(Feedback, Feedforward):
    """
    A trace is a :class:`Feedback` whose memory is not delayed, i.e. a diagram
    ``arg`` with an output wire fed back into an input.

    Parameters:
        arg : The diagram to trace.
        left : Whether to trace the wires on the left or right.

    See also
    --------
    :meth:`Diagram.trace`

    Example
    -------
    >>> from discopy import feedback
    >>> x = Ty('x')
    >>> trace = Box('f', x @ x, x @ x).trace()
    >>> assert eval(repr(trace)) == trace
    >>> assert trace.delay() == Box('f', x @ x, x @ x).delay().trace()
    """
    def __init__(self, arg: Diagram, left=False, *, dom=None, cod=None,
                 mem=None):
        super().__init__(arg, dom=dom, cod=cod, mem=mem, left=left)

    @staticmethod
    def fed_back(mem: Ty) -> Ty:
        """ The input fed back for a memory ``mem``, itself. """
        return mem

    def delay(self, n_steps=1):
        return self.arg.delay(n_steps).trace(len(self.mem), left=self.left)

    def dagger(self):
        return self.arg.dagger().trace(len(self.mem), left=self.left)

    def rotate(self, left=False):
        """
        The rotation of a trace, the trace of the rotation of its argument on
        the other side: a left trace rotates to a right trace and back.

        >>> from discopy import pivotal
        >>> x = pivotal.Ty('x')
        >>> f = pivotal.Box('f', x @ x, x @ x)
        >>> assert pivotal.Trace(f).rotate() == f.rotate().trace(left=True)

        A trace in a category with no rotation has none either:

        >>> x = Ty('x')
        >>> Box('f', x @ x, x @ x).trace().rotate()
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: A trace rotates only in a pivotal category...
        """
        if not hasattr(self.arg, "rotate"):
            raise AxiomError(messages.TRACE_HAS_NO_ROTATION.format(
                factory_name(self.ar)))
        return self.arg.rotate(left=left).trace(
            len(self.mem), left=not self.left)

    def to_drawing(self):
        return self.ar.to_drawing(self)


class Wait(Box):
    """
    The wait on a type ``x``, from ``x`` to ``x.d``: the component at ``x`` of
    the natural transformation from the identity to the delay, see
    :meth:`~discopy.abc.DelayCategory.wait`, drawn as a small loop. It is a
    primitive, which a symmetric feedback category equates to the big loop
    of the feedback of the swap, see
    :meth:`~discopy.abc.SymmetricFeedbackCategory.wait_swap`.

    Parameters:
        x : The type to wait on.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> f = Box('f', x, y)
    >>> assert Wait(x).cod == x.d and Wait(x).delay() == Wait(x.d)
    >>> Equation(f >> Wait(y), Wait(x) >> f.d).draw(
    ...     doctest="docs/_static/feedback/wait-naturality.svg")

    .. image:: /_static/feedback/wait-naturality.svg
        :align: center
    """
    serialised_attrs = ("arg", "is_dagger")
    arg: Ty = None  # ty: ignore[invalid-assignment]  # shadows Box.arg
    term_name = "wait"

    def __init__(self, arg: Ty, is_dagger: bool = False):
        self.arg = arg
        dom, cod = (arg.delay(), arg) if is_dagger else (arg, arg.delay())
        Box.__init__(self, f"Wait({arg})", dom, cod, is_dagger=is_dagger,
                     draw_as_loop=True, height=2,
                     min_width=len(arg) + 1)

    def __getnewargs__(self):
        """
        The type a wait is built from, which its delay delays.

        >>> from pickle import dumps, loads
        >>> assert loads(dumps(Wait(Ty('x')))) == Wait(Ty('x'))
        """
        return self.arg, self.is_dagger

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the wait on a type.

        Parameters:
            types : The strategy to draw the type from.
        """
        return (cls.ob.strategy() if types is None else types).map(cls)

    def dagger(self):
        """
        The dagger of a wait, from ``x.d`` back to ``x``.

        >>> wait = Wait(Ty('x'))
        >>> assert wait.dagger().dom == wait.cod and wait[::-1][::-1] == wait
        """
        return type(self)(self.arg, not self.is_dagger)

    def rotate(self, left=False):
        """
        A wait has no rotation, as the feedback of the swap it equals has
        none: its half-turn would feed its memory forward in time.

        >>> from discopy import pivotal
        >>> pivotal.Wait(pivotal.Ty('x')).r
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: ...
        """
        raise AxiomError(messages.FEEDBACK_HAS_NO_ROTATION)

    def __repr__(self):
        is_dagger = ", is_dagger=True" if self.is_dagger else ""
        return factory_name(type(self)) + f"({self.arg!r}{is_dagger})"

    def __str__(self):
        return self.name + (".dagger()" if self.is_dagger else "")

    def to_tree(self) -> dict:
        """
        Serialise by the type and the direction.

        >>> from discopy.utils import dumps, loads
        >>> wait = Wait(Ty('x')).delay().dagger()
        >>> assert loads(dumps(wait)) == wait
        """
        tree = {'factory': factory_name(type(self)), 'arg': self.arg.to_tree()}
        if self.is_dagger:
            tree['is_dagger'] = True
        return tree

    @classmethod
    def from_tree(cls, tree: dict) -> Wait:
        return cls(from_tree(tree['arg']), tree.get('is_dagger', False))


class Sum(monoidal.Sum, Box):
    """
    A feedback sum is a sum of feedback diagrams, over which delay
    distributes.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> f, g, h = Box('f', x, y), Box('g', x, y), Box('h', y, y)
    >>> assert (f + g).delay() == f.delay() + g.delay()
    >>> assert ((f + g) >> h).delay() == (f + g).delay() >> h.delay()
    """
    def delay(self, n_steps=1):
        """ The delay of a sum, the sum of the delays of its terms. """
        return self.sum_factory(
            tuple(term.delay(n_steps) for term in self.terms),
            self.dom.delay(n_steps), self.cod.delay(n_steps))


class Functor(monoidal.Functor):
    """
    A feedback functor is a monoidal functor that preserves delay, feedback
    and traces: a delayed box that is not a key of a mapping
    :code:`ar_map` goes to the delay of the image of the box, which is the
    image itself in a codomain that overrides :code:`delay` with the
    identity, e.g. :class:`~discopy.tensor.Tensor`; a callable
    :code:`ar_map` gets the delayed box. Likewise, a delayed wire that is
    not a key of a mapping :code:`ob_map` goes to the image of the wire
    itself when the objects of the codomain have no delay, e.g. the
    dimensions of a :class:`~discopy.matrix.Matrix`.

    Parameters:
        ob_map (Mapping[monoidal.Ty, monoidal.Ty]) :
            Map from :class:`monoidal.Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) :
            The codomain, :code:`Diagram` by default.

    Example
    -------
    >>> x, y, m = map(Ty, "xym")
    >>> f = Box('f', x @ m.d, y @ m)
    >>> g = Box('g', y.d @ m.d.d, x.d @ m.d)
    >>> F = Functor({x: y.d, y: x.d, m: m.d}, {f: g})

    >>> assert F(f.delay()) == F(f).delay()
    >>> assert F(f.feedback()) == F(f).feedback()
    >>> assert F(f.feedback().dagger()) == F(f).feedback().dagger()

    Let's compute the golden ratio as the trace of a Python function, i.e.
    the nested radical iterated from ``float()``, see
    :meth:`python.Function.trace <discopy.python.Function.trace>`.

    >>> from math import sqrt
    >>> from discopy import python
    >>> x = Ty('$\\\\mathbb{R}$')
    >>> f = Box('$\\\\lambda x . (x, \\\\sqrt{1 + x})$', x, x @ x)
    >>> g = Box('$\\\\frac{1 + \\\\sqrt{5}}{2}$', Ty(), x)
    >>> F = Functor(
    ...     ob_map={x: float},
    ...     ar_map={
    ...         f: lambda x: (x, sqrt(1 + x)),
    ...         g: lambda: (1 + sqrt(5)) / 2},
    ...     cod=python.Function)
    >>> assert F(f.trace())() == F(g)()

    >>> Equation(f.trace(), g).draw(doctest="docs/_static/traced/golden.svg")

    .. image:: /_static/traced/golden.svg
    """
    dom = cod = Diagram

    def __call__(self, other):
        if isinstance(other, Wait) and hasattr(self.cod, "wait") and (
                not other.is_dagger or issubclass(self.cod, DaggerCategory)
                and self.cod.has_dagger()) and (
                self(other.dom) == self(other.cod) or getattr(
                    self.cod.wait, "__func__", None)
                is not DelayCategory.wait.__func__):
            result = self.cod.wait(self(other.arg))
            return result.dagger() if other.is_dagger else result
        if isinstance(other, Trace) and not hasattr(self.cod, "trace"):
            raise AxiomError(messages.NO_TRACE.format(
                other, factory_name(self.cod)))
        if isinstance(other, Trace):
            arg = other.arg
            while len(arg.boxes) == 1 and isinstance(arg.boxes[0], Trace)\
                    and (arg.dom, arg.cod) == (
                        arg.boxes[0].dom, arg.boxes[0].cod)\
                    and arg.boxes[0].left == other.left:
                arg = arg.boxes[0].arg
            n = len(self(arg.dom)) - len(self(other.dom))
            return self.cod.trace(self(arg), n, left=other.left)
        if isinstance(other, (Wire, Box)) and other.time_step:
            cod, mapping, key = (
                self.cod.ob, self.ob_map.mapping, self.dom.ob(other))\
                if isinstance(other, Wire) else (
                    self.cod.ar, self.ar_map.mapping, other)
            if getattr(cod, "delay", FeedbackCategory.delay)\
                    is not FeedbackCategory.delay\
                    and not (isinstance(mapping, Mapping)
                             and key in mapping):
                result = self(other.reset())
                for _ in range(other.time_step):
                    result = result.delay()
                return result
            if isinstance(other, Wire) and not hasattr(cod, "delay")\
                    and isinstance(mapping, Mapping)\
                    and key not in mapping:
                return self(other.reset())
        if isinstance(other, Feedforward) and not isinstance(other, Feedback)\
                and issubclass(self.cod, DaggerCategory)\
                and self.cod.has_dagger():
            return self(other.dagger()).dagger()
        if isinstance(other, Feedback)\
                and issubclass(self.cod, FeedbackCategory)\
                and self.cod.delay is not FeedbackCategory.delay:
            left = {"left": True} if other.left else {}
            return self(other.arg).feedback(
                dom=self(other.dom), cod=self(other.cod),
                mem=self(other.mem), **left)
        if isinstance(other, Box) and other.time_step\
                and hasattr(self.cod.ar, "delay")\
                and isinstance(self.ar_map.mapping, Mapping)\
                and other not in self.ar_map.mapping:
            return self(other.reset()).delay(other.time_step)
        return super().__call__(other)


CMap = cmap.CMap[Diagram]

Diagram.box_factory = Box
Diagram.functor_factory = Functor
Diagram.feedback_factory = Feedback
Diagram.feedforward_factory = Feedforward
Diagram.trace_factory = Trace
Diagram.wait_factory = Wait
Diagram.sum_factory = Sum
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id


STRUCTURAL_BOXES = {
    "Feedback": ("feedback_factory", "A feedback of {} diagrams."),
    "Feedforward": (
        "feedforward_factory", "A feedforward of {} diagrams."),
    "Trace": ("trace_factory", "A trace of {} diagrams."),
    "Wait": ("wait_factory", "The wait of a {} diagram."),
}


def structural_boxes(
        diagram: type, box: type
        ) -> tuple[type, type, type, type]:
    """
    The :class:`Feedback`, :class:`Feedforward`, :class:`Trace` and
    :class:`Wait` of a level of the hierarchy, generated rather than written
    by hand: each subclasses the one of every level ``diagram`` subclasses
    and ``box``, lives in their module and is bound to the factory of
    ``diagram`` that builds it. A level whose trace is not a bubble, e.g.
    made of cups and caps in :mod:`~discopy.pivotal`, keeps its own
    :attr:`Diagram.trace_factory`.

    Parameters:
        diagram : The diagram class of the level.
        box : The box class of the level.

    Example
    -------
    >>> from discopy.feedback import markov, symmetric
    >>> assert issubclass(markov.Feedback, symmetric.Feedback)
    >>> assert issubclass(markov.Feedback, markov.Box)
    >>> assert markov.Diagram.feedback_factory is markov.Feedback
    >>> assert repr(markov.Trace).endswith("'discopy.feedback.markov.Trace'>")
    >>> assert issubclass(markov.Trace, markov.Feedforward)
    """
    parents = [base for base in diagram.__bases__ if issubclass(base, Diagram)]
    module, level = diagram.__module__, diagram.__module__.split('.')[-1]
    result = {}
    for name, (attr, doc) in STRUCTURAL_BOXES.items():
        own = [result["Feedback"], result["Feedforward"]]\
            if name == "Trace" else [box]
        bases = [getattr(parent, attr, None) for parent in parents]
        bases = [base for base in bases if isinstance(base, type)] or [next(
            vars(base)[attr] for base in diagram.__mro__
            if isinstance(vars(base).get(attr), type))]
        bases += own
        result[name] = subclass(name, bases, module, doc.format(level))
    for name, (attr, _) in STRUCTURAL_BOXES.items():
        if name != "Trace" or isinstance(diagram.trace_factory, type):
            setattr(diagram, attr, result[name])
    return (result["Feedback"], result["Feedforward"], result["Trace"],
            result["Wait"])


__getattr__ = deprecated_alias(__name__, {
    "Ob": "Wire",
    "Swap": "discopy.feedback.markov.Swap",
    "Permutation": "discopy.feedback.markov.Permutation",
    "Copy": "discopy.feedback.markov.Copy",
    "Discard": "discopy.feedback.markov.Discard",
})

TermBase, Variable, Constant, Application, Kappa, Let = (
    kappa_calculus(Diagram))


class Constant(TermBase.constant_factory):  # ty: ignore[unsupported-base]
    """
    A feedback box as a term. It prints as the box, ``f.d`` once delayed,
    so that the delay of a constant applies to delayed arguments, and the
    constant of a box with a ``term_name``, e.g. a :class:`Wait`, prints as
    that name, :func:`wait`, which reads its delay from its argument.

    Parameters:
        box : The box.

    Example
    -------
    >>> x = Ty('x')
    >>> f, a = Constant(Box('f', x, x)), Variable('a', x.d)
    >>> print(f.d(a))
    f.d(a)
    >>> assert f.d(a).eval() == f.box.d and f.d == Constant(f.box.d)
    """
    def __str__(self):
        name = getattr(self.box, "term_name", None)
        if name and not self.box.is_dagger:
            return name
        return str(self.box)

    def atoms(self) -> list:
        """
        The atoms of a constant: itself, undelayed when it is delayed, for
        its string to name, and none for one printed as a ``term_name``.
        """
        if getattr(self.box, "term_name", None):
            return []
        return [type(self)(self.box.delay(-self.box.time_step))]

    def delay(self, n_steps=1) -> Constant:
        """ The constant of the delay of the box, see :meth:`Box.delay`. """
        return type(self)(self.box.delay(n_steps))

    d = Wire.d


def wait(term: monoidal.TermBase) -> monoidal.TermBase:
    """
    The wait of a term of no stack, of the delay of its type: the constant
    of a :class:`Wait` applied to it, from ``e : X`` to ``wait(e) : X.d``.

    Parameters:
        term : The term to wait on.

    Example
    -------
    >>> x = Ty('x')
    >>> term = x(lambda a: wait(a))
    >>> print(term)
    x(lambda a: wait(a))
    >>> assert term.eval() == Wait(x) and term.body.cod == x.d
    """
    return term.constant_factory(
        term.functor.cod.wait_factory(term.cod))(term)


class Tuple(TermBase):  # ty: ignore[unsupported-base]
    """
    The terms of no stack side by side, which a Python function returns as
    a tuple, e.g. the outputs and the next state of a :class:`FeedbackTerm`:
    ``(a, b)`` is the application of the tuple of ``x @ y``, an identity
    that prints as nothing, to ``a`` and ``b``, see :meth:`of`.

    Parameters:
        cod : The type of the terms side by side.

    Example
    -------
    >>> x, y = Ty('x'), Ty('y')
    >>> a, b = Variable('a', x), Variable('b', y)
    >>> term = (x @ y)(lambda a, b: (b, a))
    Traceback (most recent call last):
        ...
    ValueError: Expected a block of variables next to the stack of (b, a), \
got a, b.
    >>> term = (x @ y)(lambda a, b: (a, wait(b)))
    >>> print(term)
    (x @ y)(lambda a, b: (a, wait(b)))
    >>> assert term.eval() == x @ Wait(y) and term.body == Tuple.of(
    ...     term.body.func.arg, wait(term.variables[1]))
    """
    serialised_attrs = ("cod", )

    def __init__(self, cod: Ty):
        self.cod = self.stack = cod
        self.freevars, self.offset = [], 0 if cod else None

    def __str__(self):
        return ""

    def eval(self, functor=None):
        functor = self.identity(functor)
        return functor.cod.id(functor(self.cod))

    @classmethod
    def of(cls, *terms: monoidal.TermBase) -> monoidal.TermBase:
        """
        The terms side by side: the one there is, else the tuple of their
        types applied to them, an identity on nothing when there are none.

        Parameters:
            terms : The terms, each of no stack.
        """
        if len(terms) == 1:
            return terms[0]
        if not terms:
            return cls(cls.functor.cod.ob())
        return cls(terms[0].cod.tensor(*(t.cod for t in terms[1:])))(*terms)


class Let(TermBase.let_factory):  # ty: ignore[unsupported-base]
    """
    A feedback statement, see :class:`~discopy.monoidal.Let`, whose
    canonical form also inlines an expression of several outputs into a
    :class:`Tuple` taking them in a block, in order: terms side by side
    need no name for the outputs of one.

    Example
    -------
    >>> x = Ty('x')
    >>> k, g = Constant(Box('k', x, x @ x)), Constant(Box('g', x, x))
    >>> a, b = Variable('a', x), Variable('b', x)
    >>> term = let(k(b), lambda c, d: (g(a), c, d))
    >>> print(term.canonical_form())
    (g(a), k(b))
    >>> assert term.canonical_form().eval() == term.eval()
    """
    @staticmethod
    def contractible(func, arg):
        """
        Whether a statement is a redex to contract, see
        :meth:`~discopy.monoidal.Let.contractible`, and its variable is not
        fed into a :class:`TraceTerm`: inlining it there would move its
        expression inside the trace, which free diagrams do not equate.

        >>> x, u = Ty('x'), Ty('u')
        >>> f, g = Constant(Box('f', x, x)), Constant(Box('g', x @ u, x @ u))
        >>> term = let(f(Variable('a', x)), lambda b: u.trace(
        ...     lambda w: g(b, w)))
        >>> assert term.canonical_form() == term
        """
        return monoidal.Let.contractible(func, arg)\
            and not traced(func.body, func.head)

    def canonical_form(self):
        result = super().canonical_form()
        if not isinstance(result, Let) or not result.func.variables\
                or not isinstance(result.func.body, Application):
            return result
        head, arguments = result.func.body.spine
        variables, n = list(result.func.variables), len(result.func.variables)
        if not isinstance(head, Tuple):
            return result
        for i in range(len(arguments) - n + 1):
            if arguments[i:i + n] == variables:
                inlined = Tuple.of(
                    *arguments[:i], result.arg, *arguments[i + n:])
                return inlined.canonical_form()\
                    if inlined.context == result.context else result
        return result


def traced(term: monoidal.TermBase, variable) -> bool:
    """
    Whether a variable is free in a :class:`TraceTerm` inside a term.

    >>> x, u = Ty('x'), Ty('u')
    >>> g, b = Constant(Box('g', x @ u, x @ u)), Variable('b', x)
    >>> assert traced(u.trace(lambda w: g(b, w)), b) and not traced(b, b)
    """
    if variable not in term.freevars:
        return False
    if isinstance(term, TraceTerm):
        return True
    return any(traced(part, variable) for part in term.parts
               if isinstance(part, monoidal.TermBase))


def copied(body: monoidal.TermBase) -> monoidal.TermBase | None:
    """
    The expression ``e`` of a body ``let y = e in (y, y)``, which outputs
    ``e`` twice, once to be fed back: the body of a fixpoint, see
    :meth:`~discopy.feedback.markov.Ty.fix`, else ``None``.

    >>> from discopy.feedback import markov
    >>> x = markov.Ty('x')
    >>> f = markov.Constant(markov.Box('f', x, x))
    >>> body = let(f(markov.Variable('a', x)), lambda y: Tuple.of(y, y))
    >>> assert copied(body) == f(markov.Variable('a', x))
    >>> assert copied(f) is None
    """
    if not isinstance(body, Let)\
            or not isinstance(body.func.body, Application):
        return None
    head, arguments = body.func.body.spine
    variables = list(body.func.variables)
    return body.arg if isinstance(head, Tuple)\
        and arguments == variables + variables else None


def copy_twice(expression: monoidal.TermBase) -> monoidal.TermBase:
    """
    The body ``let y = e in (y, y)`` of a fixpoint of an expression ``e``,
    see :func:`copied`.

    >>> from discopy.feedback import markov
    >>> x = markov.Ty('x')
    >>> e = markov.Constant(markov.Box('f', x, x))(markov.Variable('a', x))
    >>> assert copied(copy_twice(e)) == e
    """
    outputs: list = []
    for wire in expression.wires(expression.cod):
        outputs.append(expression.variable_factory.fresh(
            "y", wire, expression, *outputs))
    return expression.let_factory(expression.bind(
        outputs, expression.tuple_factory.of(*outputs, *outputs)),
        expression)


class TraceTerm(TermBase):  # ty: ignore[unsupported-base]
    """
    The binding of a recursive variable: ``U.trace(lambda w: e)`` binds
    ``w : U`` in a body ``e`` of no stack and feeds its last outputs, of
    type ``U``, back into ``w``, so that it evaluates to the trace of the
    diagram of ``e``. The term is named after the diagram it evaluates to,
    :class:`Trace` being the name of that diagram. A state fed back with a
    delay has a binder of its own, see :class:`FeedbackTerm`.

    Parameters:
        variables : The variables fed back, a block at the end of the
            context of the body where nothing crosses.
        body : The term whose last outputs are fed back.

    Example
    -------
    >>> x, u = Ty('x'), Ty('u')
    >>> f = Box('f', x @ u, x @ u)
    >>> a, w = Variable('a', x), Variable('w', u)
    >>> term = TraceTerm((w, ), Constant(f)(a, w))
    >>> assert term.freevars == [a] and term.cod == x
    >>> assert term.eval() == f.trace()
    >>> TraceTerm((w, ), a)
    Traceback (most recent call last):
        ...
    ValueError: Expected the outputs of a to be fed back into w.
    >>> g = Box('g', x @ u.delay(), x @ u)
    >>> u.delay().trace(lambda v: Constant(g)(a, v))
    Traceback (most recent call last):
        ...
    ValueError: Expected the outputs of g(a, v) to be fed back into v.
    """
    serialised_attrs = ("variables", "body")

    def __init__(self, variables: tuple[monoidal.Variable, ...],
                 body: monoidal.TermBase):
        assert_isinstance(body, TermBase)
        self.scan_constants(body)
        variables = tuple(variables)
        fed = body.cod[len(body.cod) - len(variables):]
        typ = body.types(variables)
        if not variables or body.stack or len(body.cod) < len(variables)\
                or typ != fed:
            raise ValueError(messages.NOT_FED_BACK.format(
                body, ", ".join(x.name for x in variables)))
        self.variables, self.body = variables, body
        self.freevars = [x for x in body.freevars if x not in variables]
        self.kappa_factory(tuple(self.freevars) + variables, body)
        self.cod = body.cod[:len(body.cod) - len(variables)]
        self.stack, self.offset = typ[:0], None

    @property
    def binder(self) -> monoidal.Kappa:
        """ The kappa of the variables fed back over the body. """
        return self.kappa_factory(self.variables, self.body)

    def __str__(self):
        binder = self.binder
        typ = self.body.types(self.variables)
        dom = f"({typ})" if len(self.variables) > 1 else str(typ)
        fixed = copied(self.body)
        if fixed is not None and fixed.cod == typ:
            names = ", ".join(x.name for x in self.variables)
            return f"{dom}.fix(lambda {names}: {fixed})"
        return f"{dom}.trace({binder.function})"

    def atoms(self) -> list:
        return self.binder.atoms()

    @property
    def constants(self):
        return self.body.constants

    def eval(self, functor=None):
        functor = self.identity(functor)
        diagram = self.kappa_factory(
            tuple(self.freevars) + self.variables, self.body).eval(functor)
        dom = diagram.dom[:len(diagram.dom) - len(
            functor(self.body.types(self.variables)))]
        return diagram.feedback(dom=dom, cod=functor(self.cod),
                                mem=functor(self.body.cod)[len(functor(
                                    self.cod)):])

    def substitute(self, substitution):
        binder = self.binder.substitute(substitution)
        return type(self)(binder.variables, binder.body)

    def count(self, variable):
        return self.binder.count(variable)

    def normal_form(self):
        return type(self)(self.variables, self.body.normal_form())

    def canonical_form(self):
        return type(self)(self.variables, self.body.canonical_form())

    def alpha_eq_under(self, scopes, others, depth=0):
        """ Traces whose binders are alike. """
        return all(type(other) is type(self) for other in others)\
            and self.binder.alpha_eq_under(
                scopes, [other.binder for other in others], depth)


class FeedbackTerm(TermBase):  # ty: ignore[unsupported-base]
    """
    The binding of a state: ``S.feedback(lambda *xs, s: (*ys, t))`` binds
    inputs ``xs`` and the state ``s : S.d``, the previous state already
    delayed, in a body whose last outputs ``t : S`` are the next state, so
    that it evaluates to the :class:`Feedback` of the diagram of the body,
    from ``X @ S.d`` to ``Y @ S``: a Mealy machine, causal however it is
    written, as the state it reads is the one of the step before.

    The term has the inputs as its stack, applied to arguments as a
    constant is. Its body may use variables bound outside of it, left of
    the inputs, which :meth:`canonical_form` binds as inputs too, applied
    to themselves, so that a term substituted for one stays outside, see
    :meth:`substitute`: substituting into the body is tightening, see
    :meth:`tighten`, which holds of streams and not of free diagrams.

    The axioms of feedback categories are rewrites of these terms:

    - vanishing: a binder of no input over the empty type is its body, see
      :meth:`canonical_form`
    - joining: a binder whose body is a binder applied to its variables is
      one binder over the tensor of the states, see :meth:`canonical_form`
    - tightening: the arguments of a binder substituted into its body, see
      :meth:`tighten`
    - strength: the outputs of the body that use no state float out, see
      :meth:`strengthen`
    - sliding: renaming the state along an isomorphism, see :meth:`slide`,
      a permutation from :mod:`~discopy.feedback.symmetric` up and none
      below, the only isomorphisms of a free category, so that terms are
      alpha-equivalent up to the isomorphisms of their states

    Parameters:
        inputs : The variables of the inputs, the stack of the term.
        state : The variables of the state, delayed, last in the context of
            the body.
        body : The term of no stack whose last outputs are the next state.

    Example
    -------
    >>> x, y, s = map(Ty, "xys")
    >>> f = Constant(Box('f', x @ s.d, y @ s))
    >>> term = s.feedback(lambda a, t: f(a, t), dom=x)
    >>> print(term)
    s.feedback(lambda a, t: f(a, t), dom=x)
    >>> assert term.stack == x and term.cod == y and term.mem == s
    >>> assert term.eval() == f.box.feedback()

    Without ``dom``, the types of the inputs are those of the arguments:

    >>> b = Variable('b', x)
    >>> assert s.feedback(lambda a, t: f(a, t))(b) == term(b)
    >>> assert x(lambda b: s.feedback(lambda t: f(b, t))).eval()\\
    ...     == f.box.feedback()

    The state is delayed:

    >>> FeedbackTerm((b, ), (Variable('t', s), ), f(b, Variable('t', s.d)))
    Traceback (most recent call last):
        ...
    ValueError: Expected the last inputs of the binder of f(b, t) to be the \
state t delayed, and its body to output the state last.
    """
    serialised_attrs = ("inputs", "state", "body")

    def __init__(self, inputs: tuple[monoidal.Variable, ...],
                 state: tuple[monoidal.Variable, ...],
                 body: monoidal.TermBase):
        assert_isinstance(body, TermBase)
        self.scan_constants(body)
        inputs, state = tuple(inputs), tuple(state)
        mem = body.cod[len(body.cod) - len(state):]
        if body.stack or len(body.cod) < len(state)\
                or body.types(state) != mem.delay():
            raise ValueError(messages.NOT_FED_FORWARD.format(
                body, ", ".join(x.name for x in state)))
        self.inputs, self.state, self.body, self.mem = (
            inputs, state, body, mem)
        bound = inputs + state
        self.freevars = [x for x in body.freevars if x not in bound]
        self.bind(tuple(self.freevars) + bound, body)
        self.stack = body.types(inputs)
        self.offset = len(self.freevars) if inputs else None
        self.cod = body.cod[:len(body.cod) - len(state)]

    @property
    def binder(self) -> monoidal.TermBase:
        """ The kappa of the free variables, the inputs and the state. """
        return self.bind(
            tuple(self.freevars) + self.inputs + self.state, self.body)

    def __str__(self):
        names = "".join(
            f" {x.name}," for x in self.inputs + self.state).rstrip(",")
        mem = str(self.mem) if len(self.mem) == 1 else f"({self.mem})"
        if self.fixed is not None:
            return f"{mem}.gfix(lambda{names}: {self.fixed})"
        dom = f", dom={self.stack}" if self.inputs else ""
        return f"{mem}.feedback(lambda{names}: {self.body}{dom})"

    @property
    def fixed(self) -> monoidal.TermBase | None:
        """
        The expression of a guarded recursive definition ``x = e``, see
        :meth:`~discopy.feedback.markov.Ty.gfix`, when the term is one: a
        binder of no input whose body copies ``e``, once as the next state.

        >>> from discopy.feedback import markov
        >>> x = markov.Ty('x')
        >>> f = markov.Constant(markov.Box('f', x.d, x))
        >>> assert x.gfix(lambda a: f(a)).fixed == f(markov.Variable('a', x.d))
        """
        return None if self.inputs else copied(self.body)

    def atoms(self) -> list:
        bound = self.inputs + self.state
        return self.mem.atoms() + self.stack.atoms() + [
            atom for atom in self.body.atoms() if atom not in bound]

    @property
    def constants(self):
        return self.body.constants

    def eval(self, functor=None):
        functor = self.identity(functor)
        return self.binder.eval(functor).feedback(
            dom=functor(self.dom), cod=functor(self.cod),
            mem=functor(self.mem))

    def close(self) -> monoidal.TermBase:
        """
        The binder of its free variables too, as inputs applied to
        themselves: the same diagram, with no free variable inside.

        Example
        -------
        >>> x, s = Ty('x'), Ty('s')
        >>> f = Constant(Box('f', x @ s.d, x @ s))
        >>> term = x(lambda a: s.feedback(lambda t: f(a, t)))
        >>> print(term.body.close())
        s.feedback(lambda a, t: f(a, t), dom=x)(a)
        >>> assert term.body.close().eval() == term.body.eval()
        """
        if not self.freevars:
            return self
        return type(self)(
            tuple(self.freevars) + self.inputs, self.state, self.body
        )(*self.freevars)

    def substitute(self, substitution):
        """
        Substitute in the arguments of the binder closed, see
        :meth:`close`, rather than in its body: a variable renamed inside
        is the same diagram, and a term substituted outside too.
        """
        closed = self.close()
        return self if closed is self else closed.substitute(substitution)

    def count(self, variable):
        bound = self.inputs + self.state
        return 0 if variable in bound else self.body.count(variable)

    def normal_form(self):
        return self.rewrite(self.body.normal_form())

    def canonical_form(self):
        """
        The canonical form of the body under a binder closed, see
        :meth:`close`, with the axioms of feedback that hold of free
        diagrams on the nose: vanishing, a binder of no input over the
        empty type is its body, and joining, a binder whose body is a
        binder applied to its variables is one binder.

        Example
        -------
        >>> x, s, u = map(Ty, "xsu")
        >>> f = Constant(Box('f', x @ s.d @ u.d, x @ s @ u))
        >>> term = s.feedback(lambda a, b: u.feedback(lambda c: f(a, b, c)))
        >>> print(term(Variable('a', x)).canonical_form())
        (s @ u).feedback(lambda a, b, c: f(a, b, c), dom=x)(a)
        >>> f = Constant(Box('f', x, x))
        >>> print(Ty().feedback(lambda: f(Variable('a', x))).canonical_form())
        f(a)

        Sliding holds on the nose too: the state comes in the order of its
        first use, see :meth:`ordered`.
        """
        result = self.rewrite(self.body.canonical_form())
        head, arguments = result.spine if isinstance(
            result, Application) else (result, [])
        if not isinstance(head, FeedbackTerm):
            return result
        return head.ordered()(*arguments) if arguments else head.ordered()

    def rewrite(self, body: monoidal.TermBase) -> monoidal.TermBase:
        """ The binder of a body rewritten, see :meth:`canonical_form`. """
        if not self.state and not self.inputs:
            return body
        closed = type(self)(self.inputs, self.state, body).close()
        head, arguments = closed.spine if isinstance(
            closed, Application) else (closed, [])
        inner, bound = head.body.spine if isinstance(
            head.body, Application) else (head.body, [])
        if not isinstance(inner, FeedbackTerm) or inner.freevars\
                or bound != list(head.inputs + head.state):
            return closed
        n = len(head.inputs)
        joined = type(self)(
            inner.inputs[:n], inner.inputs[n:] + inner.state, inner.body)
        return joined(*arguments) if arguments else joined

    def tighten(self, *arguments: monoidal.TermBase) -> monoidal.TermBase:
        """
        Tightening: the binder applied to arguments of one output each is
        the binder of the state alone, the arguments substituted into its
        body. It holds of streams, up to the order of their memory, not of
        free diagrams, see :class:`~discopy.abc.FeedbackCategory`.

        Parameters:
            arguments : The terms of no stack substituted for the inputs.

        Example
        -------
        >>> x, s = Ty('x'), Ty('s')
        >>> f, g = Constant(Box('f', x @ s.d, x @ s)), Constant(Box('g', x, x))
        >>> term = s.feedback(lambda b, t: f(b, t), dom=x)
        >>> print(term.tighten(g(Variable('a', x))))
        s.feedback(lambda t: f(g(a), t))
        """
        kappa = self.bind(self.inputs + self.state, self.body)
        variables, body = kappa.rename(*arguments)
        n = len(self.inputs)
        body = body.substitute(dict(zip(variables[:n], arguments)))
        return type(self)((), variables[n:], body)

    def strengthen(self) -> monoidal.TermBase:
        """
        Strength: the first outputs of the body that use no state, of a
        binder of no input whose body is a tuple, float out of it, see
        :class:`Tuple`. It holds of streams, up to the order of their
        memory, not of free diagrams.

        Example
        -------
        >>> x, s = Ty('x'), Ty('s')
        >>> f, g = Constant(Box('f', x @ s.d, x @ s)), Constant(Box('g', x, x))
        >>> a, b = Variable('a', x), Variable('b', x)
        >>> term = s.feedback(lambda t: (g(a), f(b, t)))
        >>> print(term.strengthen())
        (g(a), s.feedback(lambda t: f(b, t)))
        """
        head, arguments = self.body.spine if isinstance(
            self.body, Application) else (self.body, [])
        if self.inputs or not isinstance(head, Tuple):
            return self
        floated, outputs = 0, 0
        for argument in arguments:
            outputs += len(argument.cod)
            if outputs > len(self.cod) or set(argument.freevars) & set(
                    self.state):
                break
            floated += 1
        if not floated:
            return self
        rest = type(self)(
            (), self.state, Tuple.of(*arguments[floated:]))
        return Tuple.of(*arguments[:floated], rest)

    def slide(self, permutation: Sequence[int]) -> FeedbackTerm:
        """
        Sliding along a permutation of the wires of the state, the
        isomorphisms of a free symmetric category: the state is bound in
        that order and the body outputs it in that order.

        Parameters:
            permutation : The new position of each wire of the state.

        Example
        -------
        >>> from discopy.feedback import symmetric
        >>> x, s, u = map(symmetric.Ty, "xsu")
        >>> f = symmetric.Constant(symmetric.Box('f', s.d @ u.d, x))
        >>> h = symmetric.Constant(symmetric.Box('h', x, s))
        >>> k = symmetric.Constant(symmetric.Box('k', x, u))
        >>> a, b = symmetric.Variable('a', x), symmetric.Variable('b', x)
        >>> term = (s @ u).feedback(lambda c, d: (f(c, d), h(a), k(b)))
        >>> print(term.slide([1, 0]))
        (u @ s).feedback(lambda d, c: (f(c, d), k(b), h(a)))
        >>> assert term.slide([1, 0]).ordered() == term
        """
        if list(permutation) == list(range(len(self.state))):
            return self
        state = tuple(self.state[i] for i in permutation)
        n, body = len(self.cod), self.body

        def outputs(arguments):
            return arguments[:n] + [arguments[n + i] for i in permutation]
        head, arguments = body.spine if isinstance(
            body, Application) else (body, [])
        if isinstance(head, Tuple) and len(arguments) == len(body.cod):
            return type(self)(
                self.inputs, state, Tuple.of(*outputs(arguments)))
        if isinstance(body, Let) and isinstance(body.func.body, Application)\
                and isinstance(body.func.body.spine[0], Tuple)\
                and len(body.func.body.spine[1]) == len(body.cod):
            variables, expression = body.func.variables, body.arg
            arguments = outputs(body.func.body.spine[1])
        else:
            variables, expression = [], body
            for wire in self.wires(body.cod):
                variables.append(self.variable_factory.fresh(
                    "y", wire, body, *variables))
            arguments = outputs(variables)
        if list(arguments) == list(variables):
            return type(self)(self.inputs, state, expression)
        return type(self)(self.inputs, state, self.let_factory(
            self.bind(variables, Tuple.of(*arguments)), expression))

    def ordered(self) -> FeedbackTerm:
        """
        The slide of the binder, see :meth:`slide`, with its state in normal
        order, that of first use: the wires of the state are met reading
        the outputs of the body, then the next value of each wire met, and
        the others in the order of their types and of their next values.
        It does not depend on the order of the state, so that two binders
        that differ by a slide have the same normal order and sliding holds
        of canonical forms on the nose, see :meth:`canonical_form`.

        Example
        -------
        >>> from discopy.feedback import symmetric
        >>> x, s, u = map(symmetric.Ty, "xsu")
        >>> f = symmetric.Constant(
        ...     symmetric.Box('f', x @ s.d @ u.d, x @ s @ u))
        >>> term = (s @ u).feedback(lambda a, b, c: f(a, b, c), dom=x)
        >>> slid = term.slide([1, 0])
        >>> print(slid)
        (u @ s).feedback(lambda a, c, b: let(f(a, b, c), \
lambda y, y_, y__: (y, y__, y_)), dom=x)
        >>> assert slid.ordered() == term == term.ordered()
        """
        if len(self.slides()) == 1:
            return self
        head, arguments = self.body.spine if isinstance(
            self.body, Application) else (self.body, [])
        if isinstance(head, Tuple) and len(arguments) == len(self.body.cod):
            outputs = arguments[:len(self.cod)]
            following = dict(zip(self.state, arguments[len(self.cod):]))
        else:
            outputs, following = [self.body], {}
        order: list = []

        def meet(terms):
            for term in terms:
                for atom in term.atoms():
                    if atom in self.state and atom not in order:
                        order.append(atom)
                        meet([following[atom]] if atom in following else [])

        def key(variable):
            return str(variable.cod), str(following.get(variable, ""))
        meet(outputs)
        while len(order) < len(self.state):
            meet([min((x for x in self.state if x not in order), key=key)])
        return self.slide([self.state.index(x) for x in order])

    def slides(self) -> list[tuple[int, ...]]:
        """
        The permutations of the state the term slides along, see
        :meth:`slide`: all of them from :mod:`~discopy.feedback.symmetric`
        up, the identity below.
        """
        identity = tuple(range(len(self.state)))
        if not issubclass(self.functor.cod, SymmetricCategory):
            return [identity]
        return list(permutations(identity))

    def alpha_eq_under(self, scopes, others, depth=0):
        """
        Binders alike, of inputs and states of the same types, with bodies
        alpha-equivalent: a slide is not a renaming, it is absorbed by the
        canonical form instead, see :meth:`ordered`.
        """
        if not self.alike(others):
            return False
        return all(
            [x.cod for x in other.inputs] == [x.cod for x in self.inputs]
            and [x.cod for x in other.state] == [x.cod for x in self.state]
            and self.alpha_eq_bound(
                [scopes[0], scope], [self.body, other.body],
                [self.inputs + self.state, other.inputs + other.state], depth)
            for scope, other in zip(scopes[1:], others))

    @classmethod
    def from_box(cls, box: Feedback) -> FeedbackTerm:
        """
        The term of a feedback on the right, the binder of the term of its
        argument, see :meth:`~discopy.monoidal.TermBase.from_diagram`.

        Parameters:
            box : The feedback to read.

        Example
        -------
        >>> x, s = Ty('x'), Ty('s')
        >>> f = Box('f', x @ s.d, x @ s)
        >>> print(f.feedback().to_term())
        x(lambda x0: s.feedback(lambda x0, x1: f(x0, x1), dom=x)(x0))
        >>> print((Box('g', x, x) >> f.feedback()).to_term())
        x(lambda x0: s.feedback(lambda x0, x1: f(x0, x1), dom=x)(g(x0)))
        """
        kappa = cls.from_diagram(box.arg)
        n = len(kappa.variables) - len(box.mem)
        return cls.feedback_factory(
            kappa.variables[:n], kappa.variables[n:], kappa.body).ordered()


def read(cls, box: Box, arguments=()) -> monoidal.TermBase:
    """
    The term a box applied to the variables on its inputs reads as: a
    feedback on the right as a :class:`FeedbackTerm`, a trace on the right
    as the :class:`TraceTerm` of its argument with the variables on its
    inputs free in its body, any other box as its constant.

    >>> x, s = Ty('x'), Ty('s')
    >>> f, a = Box('f', x @ s.d, x @ s), Variable('a', x)
    >>> print(TermBase.read(f.feedback(), [a]))
    s.feedback(lambda x0, x1: f(x0, x1), dom=x)(a)
    >>> g = Box('g', x @ s, x @ s)
    >>> print(TermBase.read(g.trace(), [a]))
    s.trace(lambda x1: g(a, x1))
    >>> h = Box('h', x, x)
    >>> assert TermBase.read(h, [a]) == Constant(h)(a)
    """
    if isinstance(box, Trace) and not box.left:
        kappa = cls.from_diagram(box.arg)
        n = len(kappa.variables) - len(box.mem)
        inputs, fed = kappa.variables[:n], kappa.variables[n:]
        body = kappa.body.substitute(dict(zip(inputs, arguments)))
        return cls.trace_factory(fed, body)
    if isinstance(box, Feedback) and not box.left:
        return cls.feedback_factory.from_box(box)(*arguments)
    return cls.constant_factory(box)(*arguments)


TermBase.read = classmethod(read)
TermBase.constant_factory = Constant
TermBase.let_factory = Let
TermBase.trace_factory = TraceTerm
TermBase.feedback_factory = FeedbackTerm
TermBase.tuple_factory = Tuple
Term = Variable | Constant | Application | Kappa | Let | TraceTerm\
    | FeedbackTerm


Bubble = Box.from_args


# The levels with feedback subclass this one, so they are imported last.
# pylint: disable-next=wrong-import-position
from discopy.feedback import (  # noqa: E402,F401
    cat, balanced, symmetric, markov, comarkov, closed)
