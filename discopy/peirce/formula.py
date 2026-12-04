"""
Formulas of logic as lambda terms, the internal language of the free closed
Markov category on sorts, with logical constants: the connectives of
propositional logic, :mod:`~discopy.peirce.alpha`, the quantifiers and
equality of first-order and higher-order logic of any sort,
:mod:`~discopy.peirce.beta`, which both import them.

A formula evaluates directly in a model, see :meth:`Formula.eval`, is
compiled to an existential graph, see :meth:`Formula.to_diagram`, and an
existential graph reads back as a formula, see :meth:`Formula.from_diagram`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Sort
    Exp
    Diagram
    Formula
    Constant
    Variable
    Application
    Lambda
    Kappa
    Graph

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        Forall
        Exists
        Eq
        quantifier
        propositional
        latex_name

.. autodata:: Prop
.. autodata:: Top
.. autodata:: Bottom
.. autodata:: Not
.. autodata:: And
.. autodata:: Or
.. autodata:: Implies
.. autodata:: Iff

Example
-------
A formula of higher-order logic is compiled in the same way: a variable of
the sort ``X >> Prop`` is a wire of the subsets of ``X``, applied by the box
``In`` of membership. ``Forall(X >> Prop)(lambda P: Exists(X)(lambda x:
P(x)))``, every subset has an element, reads back with ``In`` as an atom and
is false in every model, the empty subset having none:

>>> from discopy.peirce.alpha import Model
>>> X = Sort("X")
>>> formula = Forall(X >> Prop)(lambda P: Exists(X)(lambda x: P(x)))
>>> diagram = formula.to_diagram()
>>> print(diagram)
~(Spider(0, 1, (X >> Prop)) >> ~((X >> Prop) @ Spider(0, 1, X) >> In))
>>> print(diagram.to_formula())
~(X >> Prop).exists(lambda x0: ~X.exists(lambda x1: In(x0, x1)))
>>> for n in (1, 2, 3):
...     M = Model(ob={"X": n})
...     assert not formula.eval(M).array.any()
...     assert formula.eval(M) == M(diagram) == diagram.to_formula().eval(M)
>>> diagram.draw(doctest="docs/_static/peirce/powerset.svg")

.. image:: /_static/peirce/powerset.svg
    :align: center
"""

from __future__ import annotations

import operator
from functools import reduce
from importlib import import_module
from inspect import signature
from itertools import count, product
from typing import TYPE_CHECKING, Callable

import numpy

from discopy import closed, frobenius, monoidal, rigid, symmetric
from discopy.peirce import alpha
from discopy.tensor import Dim, Tensor
from discopy.utils import category, classproperty, export

if TYPE_CHECKING:
    from discopy.peirce.alpha import Model


@category
class Sort(closed.markov.Ty):
    """
    A sort is the type of a formula, a closed Markov type: the truth values
    :data:`Prop` and the sorts of individuals, e.g. ``X = Sort("X")``, with
    their exponentials, e.g. the predicates ``X >> Prop`` and the
    quantifiers ``(X >> Prop) >> Prop``. Applying a sort to a string gives a
    :class:`Constant`, to a function the :class:`Kappa` of its variable.

    >>> X = Sort("X")
    >>> assert (X >> Prop).is_exp and (X >> Prop).base == Prop
    >>> assert X("x").cod == X and isinstance(X(lambda x: x), Kappa)

    ``T.forall(f)`` and ``T.exists(f)`` are ``Forall(T)(f)`` and
    ``Exists(T)(f)``, and a quantifier applied prints so:

    >>> P = (X >> Prop)("P")
    >>> assert X.forall(lambda y: P(y)) == Forall(X)(lambda y: P(y))
    >>> assert X.exists(lambda y: P(y)) == Exists(X)(lambda y: P(y))
    >>> print(Exists(X)(lambda y: P(y)))
    X.exists(lambda y: P(y))
    """
    def forall(self, function: Callable) -> Formula:
        """ The universal quantification of a function, ``Forall(T)(f)``. """
        return Forall(self)(function)

    def exists(self, function: Callable) -> Formula:
        """ The existential quantification of a function, ``Exists(T)(f)``. """
        return Exists(self)(function)


class Exp(closed.markov.Exp):
    """
    The exponential of two sorts, ``X >> Y``.

    >>> X = Sort("X")
    >>> assert isinstance((X >> Prop).inside[0], Exp)
    """
    ob = Sort


@category
class Diagram(closed.markov.Diagram):
    """
    The closed Markov diagrams of sorts, which a :class:`Formula` evaluates
    to with no model, its constants as boxes, see :meth:`Formula.eval`.

    >>> p, q = Prop("p"), Prop("q")
    >>> assert isinstance((p & q).eval(), Diagram)
    """
    ob = Sort


Sort.Under = Sort.Over = staticmethod(Exp)

CONNECTIVES = {
    "Top": 0, "Bottom": 0, "Not": 1,
    "And": 2, "Or": 2, "Implies": 2, "Iff": 2}
""" The propositional connectives by name, with the number of their
arguments of type :data:`Prop`. """

BINDERS = ("Forall", "Exists", "Eq")
""" The logical constants of a sort ``T``, ``(T >> Prop) >> Prop`` for the
quantifiers and ``T >> (T >> Prop)`` for equality. """

PYTHON = {"Or": (" | ", 2, 2, 3), "And": (" & ", 4, 4, 5),
          "Implies": (" <= ", 1, 2, 2)}
LATEX = {"Iff": (r" \leftrightarrow ", 1, 2, 2),
         "Implies": (r" \to ", 2, 3, 2),
         "Or": (r" \vee ", 3, 3, 4), "And": (r" \wedge ", 4, 4, 5)}
SYMBOLS = {"Top": r"\top", "Bottom": r"\bot",
           "Forall": r"\forall", "Exists": r"\exists"}


def latex_name(name: str) -> str:
    """
    A name as LaTeX: itself when it is one letter, upright otherwise.

    >>> print(latex_name("x"), latex_name("mortal"), latex_name("x_1"))
    x \\mathrm{mortal} \\mathrm{x\\_1}
    """
    escaped = name.replace("_", r"\_")
    return name if len(name) == 1 else rf"\mathrm{{{escaped}}}"


class Formula(closed.markov.TermBase):
    """
    A formula is a lambda term of the free closed Markov category on sorts,
    with logical constants: the connectives :data:`Top`, :data:`Bottom`,
    :data:`Not`, :data:`And`, :data:`Or`, :data:`Implies` and :data:`Iff` of
    :data:`Prop`, the quantifiers :func:`Forall`, :func:`Exists` and
    equality :func:`Eq` of any sort.

    Each dunder is sugar for applying a constant, so that the term is the
    same either way:

    ==============  ======================  ==============
    Python          formula                 dunder
    ==============  ======================  ==============
    ``~p``          ``Not(p)``              ``__invert__``
    ``p & q``       ``And(p)(q)``           ``__and__``
    ``p | q``       ``Or(p)(q)``            ``__or__``
    ``p ^ q``       ``Not(Iff(p)(q))``      ``__xor__``
    ``p <= q``      ``Implies(p)(q)``       ``__le__``
    ``p >= q``      ``Implies(q)(p)``       ``__ge__``
    ``R(x, y)``     ``R(x)(y)``             ``__call__``
    ==============  ======================  ==============

    and a Python function given to a term of type ``(T >> U) >> V`` is the
    :class:`Lambda` of its variable, ``f(lambda x: ...)`` for
    ``f(T(lambda x: ...))``.

    >>> p, q = Prop("p"), Prop("q")
    >>> assert ~p == Not(p) and p & q == And(p)(q) and p | q == Or(p)(q)
    >>> assert p ^ q == Not(Iff(p)(q)) and (p <= q) == Implies(p)(q)
    >>> assert (p >= q) == Implies(q)(p) and Iff(p, q) == Iff(p)(q)

    Note
    ----
    ``==`` is the equality of terms, and ``bool`` is not overloaded either.
    ``<=`` and ``>=`` are implication, so Python reads the chain
    ``p <= q <= r`` as ``(p <= q) and (q <= r)``: write ``(p <= q) <= r`` or
    ``p <= (q <= r)``. Terms are still sorted by ``<`` and ``>``, see
    :class:`~discopy.testable.Sortable`.

    The string of a formula reads back in Python, :meth:`to_latex` prints it
    as on the board:

    >>> print(p & ~q, p <= (q | p), p ^ q, (p <= q) <= p)
    p & ~q p <= q | p p ^ q (p <= q) <= p
    >>> print((p & ~q <= Bottom).to_latex())
    p \\wedge \\neg q \\to \\bot

    A formula evaluates in a :class:`Model` to the same truth value as its
    diagram, see :meth:`eval` and :meth:`to_diagram`, and the formula of a
    diagram is read with :meth:`~discopy.peirce.alpha.Diagram.to_formula`:

    >>> from discopy.peirce.alpha import Model
    >>> M = Model(ar={"p": True, "q": False})
    >>> formula = (p | q) & ~q
    >>> assert formula.eval(M) == M(formula.to_diagram())
    >>> assert formula.eval(M).array.all()
    >>> assert M(formula.to_diagram().to_formula().to_diagram()).array.all()

    The quantifiers ``Forall(T)``, ``Exists(T)`` of type
    ``(T >> Prop) >> Prop`` and equality ``Eq(T)`` of type
    ``T >> (T >> Prop)`` are those of any sort ``T``: a sort of individuals
    for first-order logic, ``X >> Prop`` and above for higher-order logic,
    which a model evaluates on all the subsets.

    >>> X = Sort("X")
    >>> R, S = (X >> (X >> Prop))("R"), (X >> Prop)("S")
    >>> formula = Forall(X)(lambda y: R(y, y) & ~S(y))
    >>> print(formula)
    X.forall(lambda y: R(y, y) & ~S(y))
    >>> print(formula.to_latex())
    \\forall y.\\, R(y, y) \\wedge \\neg S(y)
    >>> M = Model(ob={"X": 2}, ar={"R": [1, 0, 0, 1], "S": [0, 0]})
    >>> assert formula.eval(M) == M(formula.to_diagram())
    >>> assert formula.eval(M).array.all()

    Higher order is the same syntax, here comprehension on a set of two:

    >>> P = Variable("P", X >> Prop)
    >>> comprehension = Forall(X >> Prop)(lambda P: Exists(X >> Prop)(
    ...     lambda Q: Forall(X)(lambda y: Iff(Q(y), ~P(y)))))
    >>> M = Model(ob={"X": 2})
    >>> assert comprehension.eval(M).array.all()
    >>> assert M(comprehension.to_diagram()).array.all()

    A diagram reads back as a formula, see
    :meth:`~discopy.peirce.alpha.Diagram.to_formula`:

    >>> from discopy.peirce.beta import Box, Ty
    >>> x = Ty("X")
    >>> d = Box("R", x, x) & Box("R", x, x)[::-1]
    >>> print(d.to_formula())
    X(lambda x0: X(lambda x1: R(x0, x1) & R(x1, x0)))
    """
    functor, ob = Diagram.Functor.id(Diagram), Sort
    strategy = classmethod(closed.markov.TermBase.strategy.__func__)
    diagram = classproperty(
        lambda cls: import_module("discopy.peirce.beta").Diagram)
    """ The category of the diagrams of formulas, see :meth:`to_diagram`. """

    @classmethod
    def logical(cls, name: str, typ: Sort | None = None) -> Formula:
        """
        The logical constant of a name, of the sort ``typ`` for those of
        :data:`BINDERS`.

        Parameters:
            name : The name of a connective, a quantifier or ``"Eq"``.
            typ : The sort a quantifier binds or equality compares.

        >>> assert Formula.logical("Not") == Not
        """
        prop = cls.ob("Prop")
        if name in CONNECTIVES:
            cod = prop
            for _ in range(CONNECTIVES[name]):
                cod = prop >> cod
        elif name == "Eq":
            cod = typ >> (typ >> prop)
        else:
            cod = (typ >> prop) >> prop
        return cod(name)

    @property
    def binder(self) -> Sort | None:
        """
        The sort ``T`` of a constant named after a quantifier of type
        ``(T >> Prop) >> Prop``, or after ``Eq`` of type ``T >> (T >> Prop)``.

        >>> assert Prop("p").binder is None and Not.binder is None
        """
        cod = self.cod
        if self.name in ("Forall", "Exists") and cod.is_exp\
                and cod.exponent.is_exp:
            return cod.exponent.exponent
        if self.name == "Eq" and cod.is_exp:
            return cod.exponent
        return None

    @property
    def logic(self) -> str | None:
        """
        The name of the logical constant the term is, if it is one.

        >>> assert And.logic == "And" and Prop("And").logic is None
        """
        if not isinstance(self, self.ob.Constant)\
                or self.name not in (*CONNECTIVES, *BINDERS)\
                or self.name in BINDERS and self.binder is None:
            return None
        return self.name if self == self.logical(
            self.name, self.binder) else None

    def __call__(self, *args, left=False):
        """
        The application of a term to its arguments one after the other, a
        Python function being the abstraction of its variable.

        >>> X = Sort("X")
        >>> R, x = (X >> (X >> Prop))("R"), X("x")
        >>> assert R(x, x) == R(x)(x) and x(R, left=True) == R(x)
        """
        if left:
            other, = args
            return other(self)
        result = self
        for arg in args:
            if callable(arg) and not isinstance(arg, Formula):
                arg = result.cod.exponent.exponent(arg)
            result = result.cod.Application(result, arg)
        return result

    def __invert__(self):
        return self.logical("Not")(self)

    def __and__(self, other):
        return self.logical("And")(self, other)

    def __or__(self, other):
        return self.logical("Or")(self, other)

    def __xor__(self, other):
        return ~self.logical("Iff")(self, other)

    def __le__(self, other):
        return self.logical("Implies")(self, other)

    def __ge__(self, other):
        return self.logical("Implies")(other, self)

    def spine(self) -> tuple[Formula, list[Formula]]:
        """
        The head of a term and the arguments it is applied to, in order.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert (p & q).spine() == (And, [p, q])
        """
        head, args = self, []
        while isinstance(head, self.ob.Application):
            head, args = head.function, [head.argument] + args
        return head, args

    def binders(self) -> tuple[list[Variable], Formula]:
        """
        The variables bound by the outermost abstractions of a term, and the
        body under them.

        >>> X = Sort("X")
        >>> R = (X >> (X >> Prop))("R")
        >>> variables, body = X(lambda x: X(lambda y: R(x, y))).binders()
        >>> assert [v.name for v in variables] == ["x", "y"]
        """
        variables, body = [], self
        while isinstance(body, self.ob.Lambda):
            variables, body = variables + [body.var], body.body
        return variables, body

    @property
    def context(self) -> list[Variable]:
        """
        The variables a formula is evaluated in, the wires of its diagram:
        its free variables then those of its outermost abstractions.

        >>> X = Sort("X")
        >>> P, x = (X >> Prop)("P"), Variable("x", X)
        >>> assert X(lambda y: P(x) & P(y)).context == [x, Variable("y", X)]
        """
        variables, _ = self.binders()
        return list(dict.fromkeys(self.freevars + variables))

    def __str__(self):
        if isinstance(self, self.ob.Lambda)\
                and not isinstance(self, self.ob.Kappa):
            return f"{self.var.cod[:0]}(lambda: {self.to_python()})"
        return self.to_python()

    def inner(self):
        return self.to_python()

    def atoms(self) -> list:
        """
        The atoms of a term: those of the sort of a quantifier or ``Eq``,
        which it prints, else as for any closed term.

        >>> X = Sort("X")
        >>> assert X("c").atoms() == [X("c")]
        >>> assert Formula.logical("Eq", X).atoms() == X.atoms()
        """
        if self.logic in BINDERS:
            return self.binder.atoms()
        return super().atoms()

    def to_python(self, level: int = 0) -> str:
        """
        The term as Python, in parentheses when its precedence is below
        ``level``: 1 for ``<=``, 2 for ``|``, 3 for ``^``, 4 for ``&``, 5 for
        ``~`` and 6 for a call.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert (p | q).to_python(level=4) == "(p | q)"
        """
        text, precedence = self.python_and_precedence()
        return f"({text})" if precedence < level else text

    def python_and_precedence(self) -> tuple[str, int]:
        """ The term as Python with its precedence, see :meth:`to_python`. """
        if isinstance(self, self.ob.Lambda):
            return f"{self.var.cod}(lambda {self.var}: "\
                f"{self.body.to_python()})", 6
        head, args = self.spine()
        name = head.logic
        if name == "Not" and len(args) == 1:
            inner, pair = args[0].spine()
            if inner.logic == "Iff" and len(pair) == 2:
                return f"{pair[0].to_python(3)} ^ {pair[1].to_python(4)}", 3
            return "~" + args[0].to_python(5), 5
        if name in PYTHON and len(args) == 2:
            symbol, level, left, right = PYTHON[name]
            return args[0].to_python(left) + symbol\
                + args[1].to_python(right), level
        if name == "Eq" and len(args) == 2:
            return f"Eq({args[0].to_python()}, {args[1].to_python()})", 6
        if name in ("Forall", "Exists") and len(args) == 1:
            return f"{head.binder}.{name.lower()}("\
                f"{args[0].to_argument()})", 6
        sort = str(head.binder)[1:-1] if name in BINDERS\
            and head.binder.is_exp else str(head.binder)
        text = head.to_python(6) if isinstance(head, self.ob.Lambda)\
            else f"{name}({sort})" if name in BINDERS else str(head.name)
        if args:
            text += f"({', '.join(arg.to_argument() for arg in args)})"
        return text, 6

    def to_argument(self) -> str:
        """
        The term as Python in the arguments of a call: an abstraction as a
        Python lambda, which the call makes an abstraction again.

        >>> X = Sort("X")
        >>> assert X(lambda x: x).nested().to_argument() == "lambda x: x"
        """
        if isinstance(self, self.ob.Lambda):
            return f"lambda {self.var}: {self.body.to_python()}"
        return self.to_python()

    def to_latex(self, level: int = 0) -> str:
        """
        The term in the notation of logic as LaTeX, in parentheses when its
        precedence is below ``level``: 0 for a binder, 1 for ↔, 2 for →, 3
        for ∨, 4 for ∧, 5 for =, 6 for ¬ and 7 for an application.

        >>> p, q = Prop("p"), Prop("q")
        >>> print((p | q <= Iff(q, Top)).to_latex())
        p \\vee q \\to (q \\leftrightarrow \\top)
        """
        text, precedence = self.latex_and_precedence()
        return f"({text})" if precedence < level else text

    def _repr_latex_(self):
        """
        The formula in math mode, which a notebook shows.

        >>> print(Prop("p")._repr_latex_())
        $p$
        """
        return f"${self.to_latex()}$"

    def latex_and_precedence(self) -> tuple[str, int]:
        """ The term as LaTeX with its precedence, see :meth:`to_latex`. """
        if isinstance(self, self.ob.Lambda):
            return rf"\lambda {latex_name(self.var.name)}.\, "\
                + self.body.to_latex(), 0
        head, args = self.spine()
        name = head.logic
        if name in ("Top", "Bottom"):
            return SYMBOLS[name], 7
        if name == "Not" and len(args) == 1:
            return r"\neg " + args[0].to_latex(6), 6
        if name in LATEX and len(args) == 2:
            symbol, level, left, right = LATEX[name]
            return args[0].to_latex(left) + symbol\
                + args[1].to_latex(right), level
        if name == "Eq" and len(args) == 2:
            return f"{args[0].to_latex(6)} = {args[1].to_latex(6)}", 5
        if name in ("Forall", "Exists") and len(args) == 1:
            if isinstance(args[0], self.ob.Lambda):
                var = latex_name(args[0].var.name)
                return rf"{SYMBOLS[name]} {var}.\, "\
                    + args[0].body.to_latex(), 0
            return rf"{SYMBOLS[name]}\, " + args[0].to_latex(7), 0
        text = head.to_latex(7) if isinstance(head, self.ob.Lambda)\
            else latex_name(name or str(head.name))
        if args:
            text += f"({', '.join(arg.to_latex() for arg in args)})"
        return text, 7

    def eval(self, functor=None, context=None):
        """
        The truth value of a formula in a :class:`Model`, computed directly
        rather than through its diagram: a Boolean tensor from the sets of
        its :attr:`context` to the unit. A sort of individuals is a set of
        the size the model gives, :data:`Prop` the two truth values and
        ``T >> U`` all the functions from ``T`` to ``U``, so that a
        quantifier over a sort of higher order ranges over all of them, see
        :meth:`Model.dim`. Given anything else, a functor or nothing, it is
        the evaluation of a closed term into a closed category.

        Parameters:
            functor : A model, or the functor to evaluate the term.
            context : The variables to evaluate in, its :attr:`context` by
                default, those of its outermost abstractions appended, see
                :meth:`~discopy.closed.markov.TermBase.weaken`.

        >>> p, q = Prop("p"), Prop("q")
        >>> M = alpha.Model(ar={"p": True, "q": False})
        >>> assert (p & ~q).eval(M).array.all()
        >>> assert not (p <= q).eval(M).array.any()
        """
        if not isinstance(functor, alpha.Model):
            return super().eval(  # pylint: disable=too-many-function-args
                functor, context)  # a closed Markov term takes a context
        model, (variables, body) = functor, self.binders()
        context = self.context if context is None else list(context) + [
            var for var in variables if var not in context]
        dims = [model.dim(str(var.cod)) for var in context]
        array = numpy.array([
            bool(body.value(model, dict(zip(context, values))))
            for values in product(*map(range, dims))], dtype=bool)
        return Tensor[bool](array, Dim(*dims), Dim(1))

    def value(self, model: Model, env: dict) -> int:
        """
        The value of a term in a model, given those of its free variables
        in ``env``: an element of a sort as its index, a truth value as 0 or
        1 and a function ``f`` from ``T`` to ``U`` as the number written
        ``f(0) f(1) ...`` in base the size of ``U``, as :meth:`Model.array`
        reads it.

        >>> p, q = Prop("p"), Prop("q")
        >>> M = alpha.Model(ar={"p": True, "q": False})
        >>> assert (p | q).value(M, {}) == 1 and And(p).value(M, {}) == 0b01
        """
        if isinstance(self, self.ob.Variable):
            return env[self]
        if isinstance(self, self.ob.Lambda):
            return model.tabulate(self.cod, lambda a: self.body.value(
                model, {**env, self.var: a}))
        head, args = self.spine()
        values = [arg.value(model, env) for arg in args]
        if isinstance(head, self.ob.Constant):
            return head.call(model, values)
        result, typ = head.value(model, env), head.cod
        for value in values:
            result, typ = model.apply(result, value, typ), typ.base
        return result

    def call(self, model: Model, values: list[int]) -> int:
        """
        The value of a constant applied to the values of its arguments: a
        logical constant computes it, any other reads it off the array of
        its :meth:`to_box` in the model, its one output an element of a sort.

        >>> M = alpha.Model(ar={"p": True})
        >>> assert Implies.call(M, [1, 0]) == 0 and Prop("p").call(M, []) == 1
        """
        typ, arity = self.cod, 0
        while typ.is_exp:
            typ, arity = typ.base, arity + 1
        if len(values) < arity:
            rest = self.cod
            for _ in values:
                rest = rest.base
            return model.tabulate(rest, lambda a: self.call(
                model, values + [a]))
        name = self.logic
        if name in ("Forall", "Exists"):
            found = (model.apply(values[0], a, self.cod.exponent)
                     for a in range(model.dim(str(self.binder))))
            return int(all(found) if name == "Forall" else any(found))
        if name is not None:
            a, b = (values + [0, 0])[:2]
            return int({
                "Top": True, "Bottom": False, "Not": not a, "And": a and b,
                "Or": a or b, "Implies": not a or b, "Iff": a == b,
                "Eq": a == b}[name])
        box = self.to_box()
        dims = [model.dim(w.name) for w in (box.dom @ box.cod).inside]
        entry = numpy.asarray(model.array(box), dtype=bool).reshape(
            dims)[tuple(values)]
        if typ == self.ob("Prop"):
            return int(entry)
        image = numpy.flatnonzero(entry)
        if len(image) != 1:
            raise ValueError(f"{self.name} is not a function in {model}.")
        return int(image[0])

    @classmethod
    def wire(cls, typ: Sort) -> monoidal.Ty:
        """
        The wire of a sort in the diagram of a formula, named after it, e.g.
        ``(X >> Prop)`` for the subsets of ``X``, see :meth:`Model.dim`.

        >>> assert Formula.wire(Sort()) == Formula.diagram.ob()
        """
        return cls.diagram.ob(str(typ)) if typ else cls.diagram.ob()

    def is_individual(self) -> bool:
        """
        Whether a term is an element of a set, which its diagram gives as a
        wire: a variable, or a constant that is not logical applied to all
        the arguments it takes, all individuals, and not a truth value.

        >>> X = Sort("X")
        >>> f, x = (X >> X)("f"), Variable("x", X)
        >>> assert f(x).is_individual() and not f.is_individual()
        """
        if isinstance(self, self.ob.Variable):
            return True
        head, args = self.spine()
        return isinstance(head, (self.ob.Constant, self.ob.Variable))\
            and head.logic is None and self.cod != self.ob("Prop")\
            and not self.cod.is_exp and all(
                arg.is_individual() for arg in args)

    def to_box(self) -> alpha.Diagram:
        """
        The box of a constant, from the wires of the sorts it takes to that
        of the sort it gives, the unit for :data:`Prop`: a predicate is a
        relation and a function its graph.

        >>> from discopy.peirce import beta
        >>> assert Prop("p").to_box() == beta.Box("p", beta.unit, beta.unit)
        """
        types, cod = [], self.cod
        while cod.is_exp:
            types, cod = types + [cod.exponent], cod.base
        unit = self.diagram.ob()
        return self.diagram.Box(
            self.name, unit.tensor(*map(self.wire, types)),
            unit if cod == self.ob("Prop") else self.wire(cod))

    def to_diagram(self, dom=None, cod=None) -> alpha.Diagram:
        """
        The diagram of a formula, from the wires of its :attr:`context` to
        the unit, or with the last of them bent to the output ``cod``: a
        conjunction is a tensor, a negation a :class:`Cut`, a disjunction
        ``~(~p & ~q)``, an implication Peirce's scroll ``~(p & ~q)``, an
        existential a spider out of nothing, a universal ``~Exists(~...)``
        and equality a spider into nothing, all white. A complement these
        make of a cut is the diagram inside it, see :func:`complement`, so
        ``Forall(X)(lambda x: P(x) <= Q(x))`` is ``~Exists(X)(lambda x: P(x)
        & ~Q(x))``, with no double cut.

        A variable of a sort ``T >> Prop`` is a wire of the subsets of
        ``T``, applied by the box ``In`` of membership, one of ``T >> U`` a
        wire of the functions, applied by the box ``Ev`` of evaluation, see
        :meth:`Model.array`. An argument that is no element, e.g. an
        abstraction, is named by comprehension, see :meth:`comprehension`.

        Parameters:
            dom : The wires of the domain, those of the context by default.
            cod : The wires of the codomain, the unit by default.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert (p & q).to_diagram() == alpha.Box("p") @ alpha.Box("q")
        >>> assert (p <= q).to_diagram() == ~(alpha.Box("p") @ ~alpha.Box("q"))
        """
        context, D = self.context, self.diagram
        _, body = self.binders()
        if body.cod != self.ob("Prop"):
            raise TypeError(f"Expected a formula of type Prop, got {body}.")
        wires = [self.wire(var.cod) for var in context]
        split = len(wires) - (0 if cod is None else len(cod))
        for given, expected in ((dom, wires[:split]), (cod, wires[split:])):
            if given is not None and [w.name for w in given.inside]\
                    != [w.inside[0].name for w in expected]:
                raise ValueError(f"Expected wires {expected}, got {given}.")
        normal = body.normal_form()
        result = normal.relation(context)
        if not context and all(
                constant.logic in CONNECTIVES or constant.cod == Prop
                for constant in normal.constants):
            return propositional(result)
        if split == len(wires):
            return result
        unit = D.ob()
        dom, cod = unit.tensor(*wires[:split]), unit.tensor(*wires[split:])
        return dom @ D.spiders(0, 2, cod) >> result @ cod

    @classmethod
    def wiring(cls, context: list, targets: list) -> alpha.Diagram:
        """
        The diagram from the wires of a ``context`` to those of ``targets``,
        variables of it, each copied as many times as it occurs there and
        discarded if it does not.
        """
        D, unit = cls.diagram, cls.diagram.ob()
        if list(context) == list(targets):
            return D.id(unit.tensor(*(cls.wire(var.cod) for var in context)))
        counts = [targets.count(var) for var in context]
        copies = D.id(unit).tensor(*(
            D.id(cls.wire(var.cod)) if n == 1
            else D.spiders(1, n, cls.wire(var.cod))
            for var, n in zip(context, counts)))
        source = [(v, i) for v, n in zip(context, counts) for i in range(n)]
        target = [(v, targets[:i].count(v)) for i, v in enumerate(targets)]
        return copies >> D.permutation(
            [source.index(pair) for pair in target],
            [cls.wire(var.cod) for var, _ in source])

    def relation(self, context: list) -> alpha.Diagram:
        """
        The diagram of a formula in normal form, from the wires of a
        ``context`` holding its free variables to the unit, see
        :meth:`to_diagram`.
        """
        D, unit = self.diagram, self.diagram.ob()
        head, args = self.spine()
        name, free = head.logic, self.freevars
        if name in ("Top", "Bottom"):
            result = D.id(unit) if name == "Top" else ~D.id(unit)
        elif name == "Not":
            result = ~args[0].relation(free)
        elif name == "Iff":
            p, q = args
            return ((p <= q) & (q <= p)).relation(context)
        elif name in ("And", "Or", "Implies"):
            p, q = (arg.relation(arg.freevars) for arg in args)
            p = complement(p) if name == "Or" else p
            q = q if name == "And" else complement(q)
            result = self.wiring(
                free, args[0].freevars + args[1].freevars) >> p @ q
            result = result if name == "And" else ~result
        elif name in ("Forall", "Exists"):
            result = self.quantified(name, head.binder, args[0])
        elif name == "Eq" and all(arg.is_individual() for arg in args):
            result = self.wiring(
                free, args[0].freevars + args[1].freevars)\
                >> args[0].element() @ args[1].element()\
                >> D.Spider(2, 0, self.wire(head.binder))
        elif not all(arg.is_individual() for arg in args):
            return self.comprehension().relation(context)
        else:
            result = self.applied()
        return self.wiring(context, free) >> result

    def quantified(self, name: str, typ: Sort, predicate: Formula):
        """
        The diagram of ``Exists(typ)(predicate)``, a spider out of nothing
        on the wire of ``typ``, or of ``Forall(typ)(predicate)`` the cut of
        that of the existential of the negation.
        """
        D, free = self.diagram, self.freevars
        var = predicate.var if isinstance(predicate, self.ob.Lambda)\
            else self.ob.Variable.fresh("x", typ, predicate)
        body = predicate.body if isinstance(predicate, self.ob.Lambda)\
            else predicate(var)
        if var in free:
            fresh = self.ob.Variable.fresh(var.name, typ, self, body)
            body, var = closed.markov.Substitution({var: fresh})(body), fresh
        inside = body.relation(free + [var])
        spider = D.id(D.ob().tensor(*(self.wire(v.cod) for v in free)))\
            @ D.Spider(0, 1, self.wire(typ))
        return spider >> inside if name == "Exists"\
            else ~(spider >> complement(inside))

    def comprehension(self) -> Formula:
        """
        The formula with its first argument that is no element, e.g. an
        abstraction, replaced by a variable ``S`` that comprehension asks to
        be equal to it, extensionally.

        >>> X = Sort("X")
        >>> P, Q = (X >> Prop)("P"), ((X >> Prop) >> Prop)("Q")
        >>> print(Q(lambda x: ~P(x)).comprehension())
        (X >> Prop).exists(lambda S: X.forall(lambda u: Iff(S(u), ~P(u))) \
& Q(S))
        """
        _, args = self.spine()
        term = next(arg for arg in args if not arg.is_individual())
        var = self.ob.Variable.fresh("S", term.cod, self)
        return self.logical("Exists", term.cod)(self.ob.Lambda(
            var, var.extensional(term) & self.replace(term, var)))

    def extensional(self, other: Formula) -> Formula:
        """
        The formula that two terms of one sort are equal, extensionally:
        ``Iff`` for :data:`Prop`, for every argument for an exponential and
        ``Eq`` otherwise.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert p.extensional(q) == Iff(p, q)
        """
        typ = self.cod
        if typ == self.ob("Prop"):
            return self.logical("Iff")(self, other)
        if not typ.is_exp:
            return self.logical("Eq", typ)(self, other)
        var = self.ob.Variable.fresh("u", typ.exponent, self, other)
        return self.logical("Forall", typ.exponent)(self.ob.Lambda(
            var, self(var).extensional(other(var).normal_form())))

    def replace(self, old: Formula, new: Formula) -> Formula:
        """
        The term with a subterm replaced, outside any abstraction.

        >>> p, q = Prop("p"), Prop("q")
        >>> assert (p & q).replace(q, p) == p & p
        """
        if self == old:
            return new
        if isinstance(self, self.ob.Application):
            return self.function.replace(old, new)(
                self.argument.replace(old, new))
        return self

    def element(self) -> alpha.Diagram:
        """
        The diagram of a term that :meth:`is_individual`, from the wires of
        its free variables to that of its sort.

        >>> p = Prop("p")
        >>> assert p.element() == p.applied() == p.to_box()
        """
        if isinstance(self, self.ob.Variable):
            return self.diagram.id(self.wire(self.cod))
        return self.applied()

    def applied(self) -> alpha.Diagram:
        """
        The diagram of the head of a term applied to its arguments, all
        elements: the :meth:`to_box` of a constant, or the boxes ``Ev`` and
        ``In`` after the wire of a variable.
        """
        D, unit = self.diagram, self.diagram.ob()
        head, args = self.spine()
        variable = isinstance(head, self.ob.Variable)
        parts = ([D.id(self.wire(head.cod))] if variable else []) + [
            arg.element() for arg in args]
        result = self.wiring(self.freevars, [head] * variable + [
            var for arg in args for var in arg.freevars])\
            >> D.id(unit).tensor(*parts)
        if not variable:
            return result >> head.to_box()
        typ, rest = head.cod, [self.wire(arg.cod) for arg in args]
        if not args:
            return result >> D.Box("In", self.wire(typ), unit)
        for i, _ in enumerate(args):
            box = D.Box("In", self.wire(typ) @ rest[i], unit)\
                if typ.base == self.ob("Prop")\
                else D.Box("Ev", self.wire(typ) @ rest[i], self.wire(typ.base))
            result, typ = result >> box @ unit.tensor(*rest[i + 1:]), typ.base
        return result

    @classmethod
    def from_diagram(cls, diagram: alpha.Diagram) -> Formula:
        """
        The formula of a diagram, the abstraction of a variable for each wire
        of its domain then its codomain: a box is an atom on the variables of
        its wires, the spiders, swaps, cups and caps say which variables are
        the same, a wire inside is an existential and a cut a negation.
        A diagram in the black region is the negation of the one in white.

        >>> p, q = alpha.Box("p"), alpha.Box("q")
        >>> print(Formula.from_diagram(p @ ~q))
        p & ~q
        >>> print((p | q).negative().to_formula())
        ~~(~p & ~q)
        """
        names = count()

        def fresh(typ):
            return cls.ob.Variable(f"x{next(names)}", typ)
        boundary = [fresh(cls.ob(wire.name))
                    for wire in (diagram.dom @ diagram.cod).inside]
        result = cls.read(diagram, boundary[:len(diagram.dom)],
                          boundary[len(diagram.dom):], fresh)
        result = ~result if diagram.colour == alpha.black else result
        for var in reversed(boundary[1:]):
            result = cls.ob.Lambda(var, result)
        return cls.ob.Kappa(boundary[0], result) if boundary else result

    @classmethod
    def read(cls, diagram: alpha.Diagram, inputs: list, outputs: list,
             fresh: Callable) -> Formula:
        """
        The formula of a diagram in one region, with its boundary on the
        terms ``inputs`` and ``outputs``, see :meth:`from_diagram`.
        """
        graph = Graph(fresh, cls.ob)
        wires = [graph.node(term.cod, term) for term in inputs]
        atoms = []
        for box, offset in zip(diagram.boxes, diagram.offsets):
            ins = wires[offset:offset + len(box.dom)]
            outs = graph.plumb(box, ins)
            if outs is None:
                outs = [graph.node(cls.ob(w.name)) for w in box.cod.inside]
                atoms.append((box, ins, outs))
            wires[offset:offset + len(box.dom)] = outs
        for wire, term in zip(wires, outputs):
            graph.union(wire, graph.node(term.cod, term))
        terms, equations, bound = graph.resolve()
        formulas = equations + [
            ~cls.read(box.arg, [terms[i] for i in ins],
                      [terms[i] for i in outs], fresh)
            if isinstance(box, alpha.Cut) else cls.atom(box, [
                terms[i] for i in (outs + ins if box.is_dagger
                                   else ins + outs)])
            for box, ins, outs in atoms]
        result = reduce(operator.and_, formulas)\
            if formulas else cls.logical("Top")
        for var in reversed(bound):
            result = cls.logical("Exists", var.cod)(
                cls.ob.Lambda(var, result))
        return result

    @classmethod
    def atom(cls, box: alpha.Diagram, terms: list) -> Formula:
        """ The atom of a box on the terms of its wires, see :meth:`read`. """
        cod = cls.ob("Prop")
        for term in reversed(terms):
            cod = term.cod >> cod
        return cod(box.name)(*terms)


class Graph:
    """
    The wires of a diagram in one region as the nodes of a graph, merged by
    the spiders, cups and caps, each one a variable of the formula of the
    diagram, see :meth:`Formula.read`: given on the boundary, existential
    inside, and equated when two given ones are merged.

    >>> X = Sort("X")
    >>> graph = Graph(lambda typ: Variable("y", typ), Sort)
    >>> a, b = graph.node(X, Variable("a", X)), graph.node(X)
    >>> graph.union(a, b)
    >>> terms, equations, bound = graph.resolve()
    >>> assert terms[b] == Variable("a", X) and not equations and not bound
    """
    def __init__(self, fresh: Callable, sort: type[Sort]):
        self.fresh, self.sort = fresh, sort
        self.parent, self.sorts, self.terms = [], [], {}

    def node(self, typ: Sort, term: Formula | None = None) -> int:
        """ A new node of a sort, given the ``term`` on the boundary. """
        self.parent.append(len(self.parent))
        self.sorts.append(typ)
        if term is not None:
            self.terms[len(self.sorts) - 1] = term
        return len(self.sorts) - 1

    def find(self, node: int) -> int:
        """ The first node of the class of a node. """
        while self.parent[node] != node:
            node = self.parent[node]
        return node

    def union(self, *nodes: int):
        """ Merge the classes of some nodes. """
        roots = sorted({self.find(node) for node in nodes})
        for root in roots[1:]:
            self.parent[root] = roots[0]

    def plumb(self, box: alpha.Diagram, ins: list[int]) -> list[int] | None:
        """
        The nodes out of a spider, a permutation, a cup or a cap on the nodes
        ``ins``, merging them as it says, ``None`` for any other box.
        """
        if isinstance(box, symmetric.Permutation):
            return [ins[i] for i in box.perm]
        if isinstance(box, rigid.Cup):
            self.union(*ins)
            return []
        if isinstance(box, rigid.Cap):
            return 2 * [self.node(self.sort(box.cod.inside[0].name))]
        if isinstance(box, frobenius.Spider):
            width = len(box.typ)
            centres = [self.node(self.sort(w.name)) for w in box.typ.inside]
            for i, node in enumerate(ins):
                self.union(centres[i % width], node)
            return centres * (len(box.cod) // width)
        return None

    def resolve(self) -> tuple[dict, list, list]:
        """
        The term of each node, the equations between the given terms of one
        class and the variables of the classes with none, in order.
        """
        classes = {}
        for node in range(len(self.parent)):
            classes.setdefault(self.find(node), []).append(node)
        terms, equations, bound = {}, [], []
        for nodes in classes.values():
            given = list(dict.fromkeys(
                self.terms[node] for node in nodes if node in self.terms))
            if not given:
                bound.append(self.fresh(self.sorts[nodes[0]]))
            term = given[0] if given else bound[-1]
            equations += [term.extensional(other) for other in given[1:]]
            terms.update(dict.fromkeys(nodes, term))
        return terms, equations, bound


@Sort.extend
class Constant(Formula, closed.markov.Constant):
    """
    A constant of a formula, e.g. a proposition or a connective.

    >>> assert isinstance(Prop("p"), Constant) and isinstance(Not, Constant)
    """


@Sort.extend
class Variable(Formula, closed.markov.Variable):
    """
    A variable of a formula.

    >>> assert Variable("p", Prop).freevars == [Variable("p", Prop)]
    """


@Sort.extend
class Application(Formula, closed.markov.Application):
    """
    The application of a formula to another, e.g. ``Not(p)``.

    >>> assert isinstance(~Prop("p"), Application)
    """


@Sort.extend
class Lambda(Formula, closed.markov.Lambda):
    """
    The abstraction of a variable in a formula.

    >>> assert isinstance(Sort()(lambda: Prop(lambda p: ~p)), Lambda)
    """


@Sort.extend
class Kappa(Formula):
    """
    The outermost abstraction of a variable in a formula.

    >>> assert isinstance(Prop(lambda p: ~p), Kappa)
    """


Prop = Sort("Prop")
""" The sort of truth values. """

Top, Bottom, Not, And, Or, Implies, Iff = map(Formula.logical, CONNECTIVES)


def complement(diagram: alpha.Diagram) -> alpha.Diagram:
    """
    The complement ``~d`` of a diagram, or ``e`` when it is ``~e``, so that
    the diagram of a formula has no double cut its connectives make, see
    :meth:`Formula.to_diagram`.

    >>> p = alpha.Box("p")
    >>> assert complement(p) == ~p and complement(~p) == p
    """
    box = diagram.boxes[0] if len(diagram.boxes) == 1 else None
    if isinstance(box, alpha.Cut) and box == diagram and box.is_complement:
        return box.arg.negative()
    return ~diagram


def propositional(diagram: alpha.Diagram) -> alpha.Diagram:
    """
    The alpha diagram of a beta diagram of propositions on the unit, its
    boxes side by side, each cut the cut of the alpha diagram inside.

    >>> from discopy.peirce import beta
    >>> unit = beta.Ty()
    >>> p = beta.Box("p", unit, unit)
    >>> assert propositional(p @ ~p) == alpha.Box("p") @ ~alpha.Box("p")
    """
    result = alpha.Id(alpha.Ty.id(diagram.dom.dom))
    for box in diagram.boxes:
        result = result @ (
            alpha.Cut(propositional(box.arg)) if isinstance(box, alpha.Cut)
            else alpha.Box(box.name, alpha.Ty.id(box.dom.dom)))
    return result


def quantifier(name: str, *types: Sort) -> Formula | Callable:
    """
    The quantifier ``name`` of a sort, or of several sorts the function that
    binds one variable of each, the first one outermost.

    >>> X, Y = Sort("X"), Sort("Y")
    >>> R = (X >> (Y >> Prop))("R")
    >>> assert quantifier("Forall", X, Y)(lambda x, y: R(x, y))\\
    ...     == Forall(X)(lambda x: Forall(Y)(lambda y: R(x, y)))
    """
    if len(types) == 1:
        return Formula.logical(name, types[0])

    def bind(function):
        names = list(signature(function).parameters)
        if len(names) != len(types):
            raise TypeError(
                f"Expected a function of {len(types)} variables.")
        variables = [
            Sort.Variable(n, typ) for n, typ in zip(names, types)]
        result = function(*variables)
        for var in reversed(variables):
            result = Formula.logical(name, var.cod)(
                Sort.Lambda(var, result))
        return result
    return bind


def Forall(*types: Sort) -> Formula | Callable:  # noqa: N802
    """
    The universal quantifier of a sort ``T``, a constant of type
    ``(T >> Prop) >> Prop``, or of several sorts, see :func:`quantifier`.

    >>> X = Sort("X")
    >>> assert Forall(X).cod == (X >> Prop) >> Prop
    """
    return quantifier("Forall", *types)


def Exists(*types: Sort) -> Formula | Callable:  # noqa: N802
    """
    The existential quantifier of a sort ``T``, a constant of type
    ``(T >> Prop) >> Prop``, or of several sorts, see :func:`quantifier`.

    >>> X, Y = Sort("X"), Sort("Y")
    >>> print(Exists(X, Y)(lambda u, v: Eq(u, u)))
    X.exists(lambda u: Y.exists(lambda v: Eq(u, u)))
    """
    return quantifier("Exists", *types)


def Eq(*args: Sort | Formula) -> Formula:  # noqa: N802
    """
    Equality of a sort ``T``, a constant of type ``T >> (T >> Prop)``, or of
    two terms ``Eq(x, y)``, which is ``Eq(x.cod)(x)(y)``.

    >>> X = Sort("X")
    >>> u, v = Variable("u", X), Variable("v", X)
    >>> assert Eq(u, v) == Eq(X)(u)(v) and Eq(X).cod == X >> (X >> Prop)
    """
    if len(args) == 1 and isinstance(args[0], Sort):
        return Formula.logical("Eq", args[0])
    return Formula.logical("Eq", args[0].cod)(*args)


export(__name__)
