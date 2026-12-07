"""
The categories of :mod:`~discopy.abc` compiled to definitions of `Lean
<https://lean-lang.org>`_, read off the classes themselves.

Each :class:`~discopy.testable.Declaration` of a class is evaluated on
:class:`Term`, symbols that record what is done to them, instead of the
morphisms of a category. A :class:`~discopy.testable.Rule` gives an operation
on boundary-checked homs, e.g. ``cut`` gives ``comp : Hom C A B → Hom C B D
→ Hom C A D``. Raw morphisms have type ``C1``, with ``dom`` and ``cod`` into
``C0``; ``Hom C A B`` packages one with proofs of those boundaries. The raw
type is unindexed, as in Python. A class compiles to a Lean ``class`` of
these operations, extending its bases, with executable rules, a ``Laws``
class for its axioms and congruences, and a ``Functor`` structure whose
action also bundles boundary proofs. Objects are equal on the nose; arrows
are compared up to their chosen ``Setoid``. A class may specialise its
objects, e.g. to ``Nat`` for :class:`~discopy.abc.PRO`, see :func:`ob_type`.
The companion generated with ``python -m discopy.lean --models`` bundles
each class with that chosen relation, sharing both along its parent graph.

A category declares which of the laws it inherits are broken, see
:meth:`~discopy.testable.Declaration.failing`: its :func:`theory` is the
conjunction of the others, the structure its diagrams are meant to be the
free one of. The Lean package ``discolean/`` proves it of the diagrams of
:mod:`~discopy.monoidal` and checks every definition compiled here, see
:func:`generate`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Term
    Unsupported

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        declaration
        structure
        model
        theory
        generate
"""

from __future__ import annotations

import inspect
import re
from contextvars import ContextVar
from dataclasses import dataclass
from typing import Self, TypeVar, get_args, get_origin

from discopy import abc, monoidal
from discopy.testable import (
    Atom, Axiom, Declaration, Equation, Hom, Inequation, Obj, Rule, Var,
    position, substitute)

LEAN_NAMES = {"then": "comp", "__add__": "add", "__neg__": "neg"}
""" The Lean names of methods whose own name is a keyword there. """

SORTS = {Obj: "Ob", Atom: "Ob"}
""" The Lean type of a variable, from the sort its bound states. """


CLASS: ContextVar[type | None] = ContextVar("CLASS", default=None)
""" The class whose declaration is being evaluated, see :func:`apply`. """


class Unsupported(Exception):
    """ A declaration the compiler does not translate, with the reason. """


@dataclass(frozen=True)
class Term:
    """
    A symbol that records what is done to it: a method called on a term, or
    on the category, is a term with that method as symbol, the term and the
    arguments as arguments, and the sort of the result.

    Parameters:
        symbol : The variable, or the name of the method.
        args : The arguments of the method, terms or numbers.
        sort : ``"Ob"`` for an object, ``"Hom"`` for a morphism.
        applied : Whether the symbol is a method rather than a variable.

    >>> f, g = Term("f"), Term("g")
    >>> print((f >> g).dom)
    dom (comp f g)
    """
    symbol: str
    args: tuple = ()
    sort: str = "Hom"
    applied: bool = False

    def __str__(self):
        args = (f"({arg})" if isinstance(arg, Term) and arg.args else str(arg)
                for arg in self.args)
        return " ".join((self.name, *args))

    @property
    def name(self) -> str:
        """ The Lean name of the symbol: ``Ob`` after one returning objects
        from objects, as ``tensorOb`` is the tensor of objects. """
        name = LEAN_NAMES.get(self.symbol, self.symbol)
        is_object_operation = self.applied and self.sort == "Ob" and all(
            isinstance(arg, Term) and arg.sort == "Ob" for arg in self.args)
        return f"{name}Ob" if is_object_operation else name

    @property
    def signature(self) -> str:
        """ The Lean type of the head, e.g. ``Hom → Hom → Hom``. """
        return " → ".join([
            arg.sort if isinstance(arg, Term) else "Nat"
            for arg in self.args] + [self.sort])

    def operations(self) -> dict[str, str]:
        """ The signature of each operation the term applies. """
        result = {self.name: self.signature} if self.applied else {}
        for arg in self.args:
            if isinstance(arg, Term):
                result.update(arg.operations())
        return result

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        if name in ("dom", "cod", "l", "r", "head", "tail"):
            return Term(name, (self, ), "Ob" if name in ("dom", "cod")
                        else self.sort, True)
        return lambda *args, **kwargs: apply(name, (self, *args), kwargs,
                                             self.sort)

    def __matmul__(self, other):
        """
        The tensor, whiskering an object beside a morphism into its identity
        as :meth:`~discopy.abc.MonoidalCategory.whisker` does.
        """
        left, right = (
            apply("id", (term, ), {}, "Hom") if term.sort == "Ob"
            and {self.sort, other.sort} == {"Ob", "Hom"} else term
            for term in (self, other))
        return left.tensor(right)

    def __rshift__(self, other):
        return self.then(other)

    def __add__(self, other):
        return apply("__add__", (self, other), {}, self.sort)

    def __neg__(self):
        return apply("__neg__", (self, ), {}, self.sort)

    def __lshift__(self, other):
        return other.then(self)

    def __len__(self):
        raise Unsupported("it takes the length of a symbol")

    def __getitem__(self, key):
        raise Unsupported("it slices a symbol")


def apply(name, args, kwargs, sort) -> Term:
    """
    The term of a method applied. A call with keywords is an operation of its
    own, named after the method and its keywords in the order given, their
    values its last arguments: ``f.feedback(mem=m)`` is ``feedbackMem f m``.

    >>> f, x, m = Term("f"), Term("x", sort="Ob"), Term("m", sort="Ob")
    >>> term = f.feedback(dom=x, mem=m)
    >>> print(term, ":", term.signature)
    feedbackDomMem f x m : Hom → Ob → Ob → Hom
    """
    args = (*args, *defaults(name, args, kwargs))
    for key, value in kwargs.items():
        if not isinstance(value, Term):
            raise Unsupported(f"it calls {name} with {key}={value!r}")
    name += "".join(key.title().replace("_", "") for key in kwargs)
    return Term(name, (*args, *kwargs.values()), sort, True)


def defaults(name, args, kwargs) -> tuple:
    """
    The default numbers of a call with no keywords to a method of the class
    being evaluated, see :data:`CLASS`, after its positional arguments, so
    that ``f.delay()`` is ``f.delay(1)``. It stops at the first default
    that is not a number, e.g. ``left=False`` of a trace.
    """
    function = getattr(CLASS.get(), name, None)
    if kwargs or function is None:
        return ()
    parameters = list(inspect.signature(function).parameters.values())
    result = []
    for parameter in parameters[len(args):]:
        default = parameter.default
        if parameter.kind != parameter.POSITIONAL_OR_KEYWORD\
                or not isinstance(default, int) or isinstance(default, bool):
            break
        result.append(default)
    return tuple(result)


class Symbolic:
    """
    The category or the objects of an abstract class as symbols: calling
    one of its class methods is a term of the sort its annotation returns,
    and calling the objects themselves, including through the ``ob``
    factory, is the unit.

    >>> print(Symbolic(abc.MonoidalCategory).ob())
    unitOb
    """
    def __init__(self, cls: type):
        self.cls = cls

    def __call__(self, *args):
        return apply("unit", args, {}, "Ob")

    def Equation(self, *terms):
        """
        The equation of the terms, unchecked.

        Example
        -------
        >>> from discopy.abc import Category
        >>> assert Symbolic(Category).Equation(1, 2) == Equation(1, 2)
        """
        return Equation(*terms)

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        if name == "ob":
            return self
        if not hasattr(self.cls, name):
            raise Unsupported(f"{name} is not declared")
        returns = inspect.signature(
            getattr(self.cls, name)).return_annotation
        sort = {"C0": "Ob", "C1": "Hom"}.get(
            getattr(returns, "__name__", returns))
        if sort is None:
            raise Unsupported(f"{name} returns {returns}")
        return lambda *args, **kwargs: apply(name, args, kwargs, sort)


def render(value) -> str:
    """ The Lean expression of a term, a number or a tuple of them. """
    if isinstance(value, tuple):
        return f"({', '.join(map(render, value))})"
    if isinstance(value, Term) or isinstance(value, int)\
            and not isinstance(value, bool):
        return str(value)
    raise Unsupported(f"it evaluates to {value!r}")


@dataclass
class Compiled:
    """
    A declaration evaluated on symbols, see :func:`declaration`.

    Parameters:
        binders : The Lean binders of its variables, e.g. ``(A B : Ob)``.
        premises : The boundary of each morphism it quantifies over.
        conclusion : The typing law of a rule, the equation of an axiom.
        output : What it evaluates to on the symbols.
        boundaries : The objects its premises and conclusion mention.
    """
    binders: str
    premises: list[str]
    conclusion: str
    output: object
    boundaries: tuple = ()
    objects: tuple = ()
    arrows: tuple = ()
    result: tuple = ()

    def statement(self, prefix: str = "", names=()) -> str:
        """
        The Lean proposition of the declaration, its operations prefixed,
        e.g. by ``cat.`` outside the structure that has them as fields.
        """
        statement = " → ".join(self.premises + [self.conclusion])
        if self.binders:
            statement = f"∀ {self.binders}, {statement}"
        if not prefix:
            return statement
        names = set(names) | set(self.operations())
        words = statement.replace("(", "( ").replace(")", " )")\
            .replace(",", " ,").split(" ")
        return " ".join(prefix + word if word in names else word
                        for word in words)\
            .replace("( ", "(").replace(" )", ")").replace(" ,", ",")

    def operations(self) -> dict[str, str]:
        """ The signature of each operation the declaration applies. """
        result = {}
        terms = self.output.terms if isinstance(self.output, Equation)\
            else (self.output, )
        for term in (*terms, *self.boundaries):
            for item in term if isinstance(term, tuple) else (term, ):
                if isinstance(item, Term):
                    result.update(item.operations())
        return result


def variables(cls: type, decl: Declaration) -> tuple[dict, list]:
    """
    The scope a declaration of an abstract class is evaluated in, the
    category and its objects as :class:`Symbolic`, and its binders: each
    type parameter of sort ``Obj`` or ``Atom`` an object.
    """
    category = Symbolic(cls)
    scope: dict = {Self: category}
    for klass in cls.__mro__:
        for parameter in getattr(klass, "__type_params__", ()):
            index = position(parameter, cls)
            if index is not None:
                scope[parameter] = Symbolic(cls) if index else category
    binders = []
    for parameter in inspect.unwrap(decl.function).__type_params__:
        sort = SORTS.get(get_origin(parameter.__bound__))
        if sort is None:
            raise Unsupported(f"{parameter} is not an object")
        scope[parameter] = Term(parameter.__name__, (), "Ob")
        binders.append((parameter.__name__, sort))
    return scope, binders


def conclusion(decl: Declaration, output, scope: dict) -> tuple[str, list]:
    """
    The Lean conclusion of a declaration evaluated to an output, and the
    objects it mentions: the boundary of the term a rule concludes, the
    terms of an axiom equal two by two.
    """
    if isinstance(decl, Rule):
        _, dom, cod = get_args(substitute(decl.annotations()["return"], scope))
        term = render(output)
        return (f"dom ({term}) = {render(dom)} ∧ cod ({term}) = "
                f"{render(cod)}", [dom, cod])
    if not isinstance(output, Equation) or isinstance(output, Inequation):
        raise Unsupported(f"it evaluates to {output!r}")
    return " ∧ ".join(
        relation(left, right)
        for left, right in zip(output.terms, output.terms[1:])), []


def relation(left, right) -> str:
    """
    The Lean proposition that two terms are equal: ``=`` between objects,
    which are equal on the nose, ``≈`` between morphisms, which are equal up
    to the chosen ``Setoid`` of their category, componentwise on tuples.

    >>> f, g = Term("f"), Term("g")
    >>> X, Y = Term("X", (), "Ob"), Term("Y", (), "Ob")
    >>> print(relation((f, X), (g, Y)))
    f ≈ g ∧ X = Y
    """
    if isinstance(left, tuple):
        return " ∧ ".join(map(relation, left, right))
    symbol = "=" if getattr(left, "sort", "Hom") == "Ob" else "≈"
    return f"{render(left)} {symbol} {render(right)}"


def declaration(cls: type, decl: Declaration) -> Compiled:
    """
    A declaration of an abstract class evaluated on symbols, see
    :func:`variables`: a premise ``Hom[C1, A, B]`` is a morphism with its
    boundary as premises and ``Var[C0, x]`` the object ``x``.

    >>> from discopy.abc import Category
    >>> compiled = declaration(Category, Category.associativity)
    >>> print(compiled.output)
    Equation(comp (comp f g) h, comp f (comp g h))
    """
    token = CLASS.set(cls)
    try:
        return evaluate(cls, decl.bind(cls))
    finally:
        CLASS.reset(token)


def evaluate(cls: type, decl: Declaration) -> Compiled:
    """ The body of :func:`declaration`, with :data:`CLASS` set. """
    scope, binders = variables(cls, decl)
    arguments, premises, boundaries, arrows = {}, [], [], []
    for parameter in decl.parameters:
        kind = substitute(decl.annotations()[parameter.name], scope)
        if get_origin(kind) is Var:
            arguments[parameter.name] = get_args(kind)[1]
        elif get_origin(kind) is Hom:
            _, dom, cod = get_args(kind)
            arguments[parameter.name] = Term(parameter.name)
            arrows.append((parameter.name, dom, cod))
            binders.append((parameter.name, "Hom"))
            boundaries += [dom, cod]
            premises += [f"dom {parameter.name} = {render(dom)}",
                         f"cod {parameter.name} = {render(cod)}"]
        else:
            raise Unsupported(f"it quantifies over {kind}")
    output = decl.function(scope[Self], **arguments)
    if output is NotImplemented:
        return Compiled("", [], "", output)
    statement, objects = conclusion(decl, output, scope)
    result = result_boundaries(substitute(decl.annotations()["return"], scope))
    return Compiled(group(binders), premises, statement, output,
                    tuple(boundaries + objects),
                    tuple(name for name, sort in binders if sort == "Ob"),
                    tuple(arrows), result)


def result_boundaries(annotation) -> tuple:
    """ The hom boundaries in a rule or equation's return annotation. """
    origin, args = get_origin(annotation), get_args(annotation)
    if origin is Equation:
        return result_boundaries(args[0])
    if origin is Hom:
        return args[1:]
    if origin is tuple:
        return tuple(map(result_boundaries, args))
    return ()


def group(binders: list[tuple[str, str]]) -> str:
    """ Lean binders, one per sort, e.g. ``(A B : Ob) (f : Hom)``. """
    groups: dict[str, list[str]] = {}
    for name, sort in binders:
        groups.setdefault(sort, []).append(name)
    return " ".join(
        f"({' '.join(names)} : {sort})" for sort, names in groups.items())


def declarations(cls: type) -> dict[str, tuple[Declaration, Compiled]]:
    """
    The rules then the axioms a class states itself, evaluated on symbols,
    leaving out the axioms it declares inapplicable.
    """
    result = {}
    for kind in (Rule, Axiom):
        for name, value in vars(cls).items():
            if isinstance(value, kind):
                compiled = declaration(cls, value)
                if compiled.output is not NotImplemented:
                    result[name] = (value, compiled)
    return result


def bases(cls: type) -> list[type]:
    """ The abstract classes of :mod:`~discopy.abc` a class extends. """
    return [base for base in cls.__bases__
            if base.__module__ == abc.__name__
            and issubclass(base, abc.Category)]


OBJECTS = {abc.Nat: "Nat", type(None): "Unit"}
""" The Lean type of the objects a class specialises its bases to. """


def ob_type(cls: type) -> str:
    """
    The Lean type of the objects of an abstract class: ``Ob``, unless it or
    one of its bases specialises them, e.g. :class:`~discopy.abc.PRO` to
    ``Nat`` and :class:`~discopy.abc.Monoid` to the single object ``Unit``.

    >>> print(ob_type(abc.PROB), ob_type(abc.Group), ob_type(abc.Category))
    Nat Unit Ob
    """
    found = set()
    for base in getattr(cls, "__orig_bases__", ()):
        origin, args = get_origin(base) or base, get_args(base)
        if origin not in bases(cls):
            continue
        if len(origin.__type_params__) < 2 or isinstance(args[0], TypeVar):
            found.add(ob_type(origin))
        elif args[0] in OBJECTS:
            found.add(OBJECTS[args[0]])
        else:
            raise Unsupported(f"its objects are {args[0]}")
    if len(found) > 1:
        raise Unsupported(f"its objects are {' and '.join(sorted(found))}")
    return found.pop() if found else "Ob"


def type_arguments(cls: type, prime: str = "") -> str:
    """ The Lean arguments of a class, e.g. ``C0 C1`` or ``C1``. """
    return f"C1{prime}" if ob_type(cls) != "Ob" else f"C0{prime} C1{prime}"


SIGNATURE_SORTS = {"C0": "Ob", "C1": "Hom", "int": "Nat", "bool": "Bool"}
""" The Lean type of an annotation of the methods of :mod:`~discopy.abc`. """


def method(cls: type, name: str) -> tuple[str, str]:
    """
    The Lean name and signature of a method of a class read off its
    annotations, a morphism ``self`` first unless it is a class method, e.g.
    a property, and variadic arguments as one more.

    >>> method(abc.ColouredMonoid, "tensor")
    ('tensor', 'Hom → Hom → Hom')
    """
    value = vars(cls)[name]
    is_classmethod = isinstance(value, classmethod)
    signature = inspect.signature(
        value.fget if isinstance(value, property) else getattr(cls, name))
    parameters = list(signature.parameters.values())[
        0 if is_classmethod else 1:]
    sorts = [] if is_classmethod else ["Hom"]
    for annotation in [parameter.annotation for parameter in parameters if
                       parameter.kind != parameter.VAR_KEYWORD]\
            + [signature.return_annotation]:
        sort = SIGNATURE_SORTS.get(
            getattr(annotation, "__name__", annotation))
        if sort is None:
            raise Unsupported(f"{name} takes or returns {annotation}")
        sorts.append(sort)
    if any(parameter.kind in (parameter.KEYWORD_ONLY, parameter.VAR_KEYWORD)
           for parameter in parameters):
        raise Unsupported(f"{name} takes keywords")
    name = LEAN_NAMES.get(name, name)
    is_object_operation = set(sorts) == {"Ob"} and len(sorts) > 1
    return f"{name}Ob" if is_object_operation else name, " → ".join(sorts)


def takes_keywords(function) -> bool:
    """
    Whether a method takes keyword-only arguments, so that each of its calls
    with keywords is an operation of its own, see :func:`apply`, and the
    method itself is not one.
    """
    parameters = inspect.signature(function).parameters.values()
    return any(parameter.kind == parameter.KEYWORD_ONLY
               for parameter in parameters)


def operations(cls: type) -> dict[str, str]:
    """
    The signature of each operation of a class and of its bases: those its
    rules and axioms apply, then its abstract methods.
    """
    result = {"dom": "Hom → Ob", "cod": "Hom → Ob"}
    for base in bases(cls):
        result.update(operations(base))
    found = [item for _, compiled in declarations(cls).values()
             for item in compiled.operations().items()]
    found += [method(cls, name) for name, value in vars(cls).items()
              if getattr(getattr(value, "__func__", value),
                         "__isabstractmethod__", False)
              and not takes_keywords(
                  getattr(value, "fget", None) or getattr(cls, name))]
    for name, signature in found:
        if result.setdefault(name, signature) != signature:
            raise Unsupported(f"{name} is {result[name]} and {signature}")
    return result


def summary(obj) -> str:
    """
    The first sentence of a docstring, on one line, its reStructuredText
    read as Markdown.

    >>> print(summary(abc.SpacialCategory))
    A spacial category is a `MonoidalCategory` where scalars slide: a \
scalar `s : I -> I` on the left of any morphism is the same scalar on its \
right, see `Selinger10`.
    """
    doc = " ".join((inspect.getdoc(obj) or "").split())
    doc = re.sub(r"`([^`<]*) <([^>]*)>`_", r"[\1](\2)", doc)
    doc = re.sub(r"(:[a-z:]+:)?``?([^`]*)``?", r"`\2`", doc)
    doc = doc.replace("`~", "`").replace("`t:`", "`")
    sentence = re.split(r"(?<=[a-z`)])\.\s+(?=[A-Z])", doc)[0]
    return sentence.rstrip(".") + "."


def typed_expression(value, arrows=(), prefix="cat.", raw=False) -> str:
    """ Render a program on bundled homs, erasing proofs only for comparison.

    Boundary projections of an annotated variable reduce to its annotation.
    The operations themselves consume and return homs, so Lean checks the
    boundaries of every intermediate composition too.
    """
    if isinstance(value, tuple):
        terms = (typed_expression(x, arrows, prefix, raw) for x in value)
        return f"({', '.join(terms)})"
    if not isinstance(value, Term):
        return render(value)
    if value.symbol in ("dom", "cod"):
        arg, = value.args
        for name, dom, cod in arrows:
            if arg == Term(name):
                return typed_expression(dom if value.symbol == "dom" else cod,
                                        arrows, prefix)
    if value.applied:
        args = [wrap(typed_expression(arg, arrows, prefix))
                for arg in value.args]
        if value.name == "comp":
            args[1] = f"(Hom.cast {args[1]} (by simp) rfl)"
        result = " ".join([prefix + value.name, *args])
    else:
        result = value.symbol
    return f"({result} : C1)" if raw and value.sort == "Hom" else result


def typed_binders(compiled: Compiled, category: str) -> str:
    """ The annotations, with homs instead of boundary premises. """
    binders = [(name, "C0") for name in compiled.objects]
    binders += [(name, f"Hom {category} "
                 + " ".join(wrap(typed_expression(x)) for x in (dom, cod)))
                for name, dom, cod in compiled.arrows]
    return group(binders)


def typed_relation(left, right, arrows=(), result=()) -> str:
    """ Compare the underlying syntax, even when object expressions differ. """
    if isinstance(left, tuple):
        return " ∧ ".join(
            typed_relation(x, y, arrows, result[i] if result else ())
            for i, (x, y) in enumerate(zip(left, right)))
    symbol = "=" if getattr(left, "sort", "Hom") == "Ob" else "≈"
    if symbol == "≈" and result:
        expected = "Hom cat " + " ".join(
            wrap(typed_expression(bound, arrows)) for bound in result)
        terms = [f"((Hom.cast ({typed_expression(term, arrows)}) "
                 "(by simp) (by simp) "
                 f": {expected}) : C1)" for term in (left, right)]
        return f"{terms[0]} ≈ {terms[1]}"
    return (f"{typed_expression(left, arrows, raw=True)} {symbol} "
            f"{typed_expression(right, arrows, raw=True)}")


def operation_rule(cls: type, name: str) -> Compiled | None:
    """ The rule that types an operation, including the inherited rules. """
    for klass in cls.__mro__:
        if klass.__module__ != abc.__name__:
            continue
        for decl, compiled in declarations(klass).values():
            if isinstance(decl, Rule) and compiled.output.name == name:
                return compiled
    if name == "tensor" and cls is abc.ColouredMonoid:
        rule = declaration(abc.Category, abc.Category.cut)
        rule.output = Term("tensor", rule.output.args, applied=True)
        return rule
    # Dagger has no @rule yet: its abstract operation reverses a hom.
    if name == "dagger":
        a, b = Term("A", sort="Ob"), Term("B", sort="Ob")
        return Compiled(
            "", [], "", Term("dagger", (Term("f"),), applied=True),
            objects=("A", "B"), arrows=(("f", a, b),), result=(b, a))
    return None


def typed_signature(cls: type, name: str, signature: str) -> str:
    """ Bundle boundaries in the operation, not in separate typing axioms.

    Operations whose typing cannot yet be extracted are rejected, rather
    than silently exposing an unconstrained operation on raw syntax.
    """
    if "Hom" not in signature:
        return signature.replace("Ob", "C0")
    rule = operation_rule(cls, name)
    if rule is None or any(not isinstance(arg, Term) or arg.applied
                           for arg in rule.output.args):
        raise Unsupported(f"the bundled typing of {name} is not compiled yet")
    arguments = {arg.symbol for arg in rule.output.args}
    implicit = [x for x in rule.objects if x not in arguments]
    types = dict.fromkeys(rule.objects, "C0")
    types.update({x: "Hom toArrowBoundary " + " ".join(
        wrap(typed_expression(bound, prefix="")) for bound in (a, b))
                  for x, a, b in rule.arrows})
    binders = (["{" + " ".join(implicit) + " : C0}"] if implicit else [])
    binders += [f"({arg.symbol} : {types[arg.symbol]})"
                for arg in rule.output.args]
    result = "Hom toArrowBoundary " + " ".join(
        wrap(typed_expression(bound, prefix="")) for bound in rule.result)
    return " → ".join([*binders, result])


def structure(cls: type) -> str:
    """
    The Lean class of an abstract category. Raw arrows are ``C1``; rule
    inputs and outputs are boundary-checked ``Hom`` subtypes. A rule is an
    executable definition, not a pair of domain/codomain axioms. Axioms use
    the same hom binders and compare the underlying arrows up to a setoid.

    Parameters:
        cls : An abstract class, e.g. :class:`~discopy.abc.Category`.

    >>> print(structure(abc.DaggerCategory).splitlines()[2])
      dagger : {A B : C0} → (f : Hom toArrowBoundary A B) → \
Hom toArrowBoundary B A
    """
    name, parents = cls.__name__, bases(cls)
    inherited: dict[str, str] = {}
    for base in parents:
        inherited.update(operations(base))
    own = {operation: signature
           for operation, signature in operations(cls).items()
           if operation not in inherited}
    declared = declarations(cls)
    extends = ", ".join(f"{base.__name__} "
                        + (type_arguments(base) if ob_type(base) != "Ob"
                           else "C0 C1") for base in parents)
    extends = extends or "UnindexedCategory C0 C1"
    lines = [f"/-- `{abc.__name__}.{name}`: {summary(cls)} -/",
             f"class {name} "
             + ("(C0 : outParam (Type u)) "
                if ob_type(cls) == "Ob" else "")
             + "(C1 : Type v)"
             + f" extends {extends} where"]
    # Object operations precede arrow operations whose hom types use them.
    ordered = sorted(own.items(), key=lambda item: "Hom" in item[1])
    lines += [f"  {operation} : {typed_signature(cls, operation, signature)}"
              for operation, signature in ordered
              if operation not in ("dom", "cod")
              and (parents or operation not in ("id", "comp"))]
    if cls is abc.MonoidalCategory:
        lines += [
            "  tensorOb_assoc : ∀ X Y Z, tensorOb (tensorOb X Y) Z = "
            "tensorOb X (tensorOb Y Z)",
            "  unitOb_tensor : ∀ X, tensorOb unitOb X = X",
            "  tensorOb_unit : ∀ X, tensorOb X unitOb = X"]
    lines.append("")
    lines += [f"instance : ArrowBoundaryClass ({name} "
              f"{type_arguments(cls)}) C0 C1 :=",
              "  ⟨fun cat => cat.toArrowBoundary⟩", ""]
    if cls is abc.MonoidalCategory:
        lines += ["attribute [simp] MonoidalCategory.tensorOb_assoc "
                  "MonoidalCategory.unitOb_tensor "
                  "MonoidalCategory.tensorOb_unit", ""]
    for law_name, (decl, compiled) in declared.items():
        if isinstance(decl, Rule):
            result = " ".join(
                wrap(typed_expression(x)) for x in compiled.result)
            lines += [f"/-- `{law_name}`: {summary(decl)} -/",
                      f"def {name}.{law_name} "
                      f"(cat : {name} {type_arguments(cls)}) "
                      f"{typed_binders(compiled, 'cat')} :",
                      f"    Hom cat {result} :=",
                      "  " + typed_expression(
                          compiled.output, compiled.arrows),
                      ""]
    axioms = [(law_name, decl, compiled)
              for law_name, (decl, compiled) in declared.items()
              if isinstance(decl, Axiom)]
    laws = []
    for law_name, decl, compiled in axioms:
        statement = " ∧ ".join(
            typed_relation(x, y, compiled.arrows, compiled.result)
            for x, y in zip(compiled.output.terms, compiled.output.terms[1:]))
        binders = typed_binders(compiled, "cat")
        laws.append((law_name, summary(decl),
                     f"∀ {binders}, {statement}" if binders else statement))
    for operation, signature in own.items():
        if not signature.endswith("Hom") or "Hom →" not in signature:
            continue
        rule = operation_rule(cls, operation)
        if rule is None:
            raise Unsupported(
                f"the congruence of {operation} has no typing rule")
        arrows = tuple(item for n, a, b in rule.arrows
                       for item in ((n, a, b), (n + "'", a, b)))
        binders = typed_binders(
            Compiled("", [], "", None, objects=rule.objects, arrows=arrows),
            "cat")
        args = rule.output.args
        left = Term(operation, args, applied=True)
        primed = tuple(Term(a.symbol + "'") if isinstance(a, Term)
                       and any(a.symbol == n for n, _, _ in rule.arrows) else a
                       for a in args)
        right = Term(operation, primed, applied=True)
        premises = [f"{n} ≈ {n}'" for n, _, _ in rule.arrows]
        laws.append((f"{operation}_congruence",
                     f"`{operation}` respects equivalence of typed arrows.",
                     f"∀ {binders}, " + " → ".join(premises + [
                         typed_relation(left, right, arrows)])))
    for law_name, doc, statement in laws:
        lines += [f"/-- {doc} -/",
                  f"def {name}.{law_name} (cat : {name} {type_arguments(cls)})"
                  " [Setoid C1] : Prop :=",
                  f"  {statement}", ""]
    lines.append(f"/-- The laws of `{name}`, up to the `Setoid` of `C1`. -/")
    lines.append(
        f"class {name}.Laws (cat : {name} {type_arguments(cls)})"
        " [Setoid C1] : Prop"
        + "".join(
            (" extends " if i == 0 else ", ")
            + f"to{base.__name__} : {base.__name__}.Laws cat.to{base.__name__}"
            for i, base in enumerate(parents))
        + (" where" if laws else ""))
    lines += [f"  {law_name} : cat.{law_name}" for law_name, _, _ in laws]
    text = "\n".join(lines) + "\n\n" + functor(cls, own)
    return text if ob_type(cls) == "Ob"\
        else re.sub(r"\bC0\b'?", ob_type(cls), text)


def wrap(expression: str) -> str:
    """ An expression in parentheses when it is an application. """
    return f"({expression})" if " " in expression else expression


def preservation(name: str, signature: str) -> Compiled:
    """
    That a functor preserves an operation no rule concludes, on any
    arguments, e.g. ``ob (cat.tensorOb X Y) = cat'.tensorOb (ob X) (ob Y)``.
    """
    *sorts, sort = signature.split(" → ")
    names = {"Ob": iter("XYZW"), "Hom": iter("fghk"), "Nat": iter("nm"),
             "Bool": iter("bc")}
    args = [(next(names[s]), s) for s in sorts]
    sent = {"Ob": "ob {}", "Hom": "map {}", "Nat": "{}", "Bool": "{}"}
    source = " ".join([f"cat.{name}", *(arg for arg, _ in args)])
    target = " ".join([f"cat'.{name}", *(
        wrap(sent[s].format(arg)) for arg, s in args)])
    binders = [(arg, {"Ob": "C0", "Hom": "C1"}.get(s, s)) for arg, s in args]
    return Compiled(group(binders),
                    [], f"{sent[sort].format(wrap(source))} = {target}", None)


def functor(cls: type, own: dict[str, str]) -> str:
    """ Functors map homs to homs, including boundary proofs in ``map``. """
    name, parents = cls.__name__, bases(cls)
    extends = ", ".join(f"to{base.__name__} : {base.__name__}.Functor "
                        f"cat.to{base.__name__} "
                        f"cat'.to{base.__name__}" for base in parents)
    lines = [f"/-- A functor of `{name}`",
             "preserving typing by construction. -/",
             f"structure {name}.Functor (cat : {name} {type_arguments(cls)})"
             f" (cat' : {name} {type_arguments(cls, chr(39))})"
             " [Setoid C1] [Setoid C1']"
             + (f" extends {extends}" if extends else "") + " where"]
    if not parents:
        lines += ["  ob : C0 → C0'",
                  "  map : {A B : C0} → Hom cat A B → "
                  "Hom cat' (ob A) (ob B)",
                  "  respects : ∀ {A B} (f g : Hom cat A B), "
                  "f ≈ g → (map f : C1') ≈ (map g : C1')"]
    for operation, signature in own.items():
        if operation in ("dom", "cod"):
            continue
        if "Hom" not in signature:
            lines.append(f"  ob_{operation} : "
                         + preservation(operation, signature).statement())
            continue
        rule = operation_rule(cls, operation)
        if rule is None:
            raise Unsupported(
                f"preservation of {operation} has no typing rule")
        source = typed_expression(rule.output, rule.arrows)
        target = " ".join([f"cat'.{operation}", *(
            wrap(f"{'ob' if arg.sort == 'Ob' else 'map'} "
                 + typed_expression(arg, rule.arrows))
            for arg in rule.output.args)])
        lines.append(f"  map_{operation} : ∀ {typed_binders(rule, 'cat')}, "
                     f"(map ({source}) : C1') ≈ ({target} : C1')")
    return "\n".join(lines) + "\n"


def model(cls: type) -> str:
    """ Bundle operations and a chosen boundary-compatible setoid.

    Parent projections share their operations and relation by construction.

    >>> "toCategoryModel : Category.Model" in model(abc.MonoidalCategory)
    True
    """
    name, parents = cls.__name__, bases(cls)
    arguments = type_arguments(cls)
    parameters = ("(C0 : outParam (Type u)) "
                  if ob_type(cls) == "Ob" else "") + "(C1 : Type v)"
    extends = [f"{name} {arguments}"] + [
        f"to{base.__name__}Model : {base.__name__}.Model "
        + (type_arguments(base) if ob_type(base) != "Ob" else "C0 C1")
        for base in parents]
    if not parents:
        extends.append("Setoid C1")
    lines = [f"/-- `{name}` with its chosen equivalence. -/",
             f"class {name}.Model {parameters} extends "
             + ", ".join(extends) + (" where" if not parents else "")]
    if not parents:
        lines += ["  equiv_boundary : ∀ {f g : C1}, r f g → "
                  "(dom f, cod f) = (dom g, cod g)"]
    lines += ["", f"instance : ArrowBoundaryClass ({name}.Model "
              f"{arguments}) C0 C1 :=",
              "  ⟨fun cat => cat.toArrowBoundary⟩", "",
              "/-- The inherited obligations for exactly this relation. -/",
              f"abbrev {name}.Model.Laws (cat : {name}.Model {arguments}) "
              ": Prop :=",
              f"  @{name}.Laws {arguments} cat.to{name} cat.toSetoid", "",
              "/-- Functors use precisely the two models' chosen "
              "relations. -/",
              f"abbrev {name}.Model.Functor (cat : {name}.Model {arguments}) "
              f"(cat' : {name}.Model {type_arguments(cls, chr(39))}) :=",
              f"  @{name}.Functor {arguments} {type_arguments(cls, chr(39))} "
              f"cat.to{name} cat'.to{name} cat.toSetoid cat'.toSetoid", ""]
    text = "\n".join(lines)
    return text if ob_type(cls) == "Ob" else re.sub(
        r"\bC0\b'?", ob_type(cls), text)


def theory(category: type, cls: type) -> str:
    """
    The Lean proposition that a structure of an abstract class has the laws
    a category below it does not declare broken or inapplicable: the
    structure its diagrams are meant to be the free one of.

    Parameters:
        category : A concrete category, e.g.
            :class:`~discopy.monoidal.Diagram`.
        cls : The abstract class whose operations it is stated with.

    >>> from discopy.monoidal import Diagram
    >>> print(theory(Diagram, abc.MonoidalCategory).splitlines()[-1])
    ... # doctest: +NORMALIZE_WHITESPACE
      cat.unitality ∧ cat.associativity ∧ cat.tensor_unitality ∧
      cat.tensor_associativity ∧ cat.tensor_unit ∧ cat.left_whiskering ∧
      cat.right_whiskering ∧ cat.tensor_whiskering
    """
    laws = [
        name for klass in reversed(cls.__mro__)
        if klass.__module__ == abc.__name__ and issubclass(klass, abc.Category)
        for name, (decl, _) in declarations(klass).items()
        if isinstance(decl, Axiom) and not getattr(category, name).broken
        and getattr(category, name).applicable]
    module = category.__module__.removeprefix("discopy.")
    return "\n".join([
        f"/-- The laws of `{cls.__name__}` that `{module}."
        f"{category.__name__}` does not declare broken. -/",
        f"def {module} (cat : {cls.__name__} {type_arguments(cls)})"
        " [Setoid C1] : Prop :=",
        "  " + " ∧ ".join(f"cat.{name}" for name in laws)])


THEORIES = ((monoidal.Diagram, abc.MonoidalCategory), )
""" The theories :func:`generate` states: of each category, with a class. """


def generate(models: bool = False) -> str:
    """
    The Lean file of every class of :mod:`~discopy.abc` the compiler
    translates, in order, and of the :data:`THEORIES`, listing the classes it
    does not translate with the reason, a class whose base it does not
    translate included. Run ``python -m discopy.lean`` to print it, as
    ``discolean/DisCoLean/ABC.lean`` is. With ``models=True``, generate its
    companion ``ABC/Model.lean`` instead.
    """
    compiled, skipped, parts = set(), [], []
    for cls in vars(abc).values():
        if not (isinstance(cls, type) and issubclass(cls, abc.Category))\
                or cls.__module__ != abc.__name__\
                or not inspect.isabstract(cls):
            continue
        missing = [base.__name__ for base in bases(cls)
                   if base not in compiled]
        try:
            if missing:
                raise Unsupported(f"it extends {', '.join(missing)}")
            compiled_structure = structure(cls)
            parts.append(model(cls) if models else compiled_structure)
            compiled.add(cls)
        except Unsupported as reason:
            skipped.append(f"- `{cls.__name__}`: {reason}")
    for category, cls in (() if models else THEORIES):
        parts.append(theory(category, cls) + "\n")
    if models:
        return "\n".join([
            "import DisCoLean.ABC", "",
            "/-! Generated by `python -m discopy.lean --models`. -/", "",
            "namespace DisCoLean.ABC", "",
            "open CategoryTheory (ArrowBoundaryClass)", "",
            "universe u v u' v'", "",
            "variable {C0 : Type u} {C1 : Type v} {C0' : Type u'}"
            " {C1' : Type v'}", "",
            *parts, "end DisCoLean.ABC", ""])
    return "\n".join([
        "import DisCoLean.Mathlib.CategoryTheory.Category.Unindexed",
        "", "/-!",
        f"# The categories of `{abc.__name__}`",
        "",
        "Generated by `python -m discopy.lean` from the classes of",
        f"`{abc.__name__}`: do not edit. Each class has the operations"
        " of its",
        "rules, axioms and abstract methods. The parameters `C0` and `C1`",
        "are the objects and raw arrows, as in Python. Every rule",
        "takes and returns `Hom`, bundling its boundary proofs. Each axiom",
        "and congruence compares the raw arrows up to their chosen `Setoid`."
        " The classes it",
        "does not compile yet:",
        "", *skipped, "-/", "",
        "namespace DisCoLean.ABC", "",
        "open CategoryTheory (ArrowBoundary ArrowBoundaryClass "
        "UnindexedCategory)",
        "open CategoryTheory.ArrowBoundary (Hom)", "",
        "universe u v u' v'", "",
        "variable {C0 : Type u} {C1 : Type v} {C0' : Type u'}"
        " {C1' : Type v'}", "",
        *parts, "end DisCoLean.ABC", ""])


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models", action="store_true")
    print(generate(models=parser.parse_args().models), end="")
