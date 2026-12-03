import sys
from discopy.closed.monoidal import *
from discopy import closed, cat, monoidal
from discopy.testable import Related
from discopy.utils import dumps, loads
from pytest import mark, raises


def loads_renamed(data: bytes):
    """ Load a pickle of main, from before ``biclosed`` was renamed. """
    import io
    import pickle

    class Unpickler(pickle.Unpickler):
        def find_class(self, module, name):
            return super().find_class(module.replace(
                "discopy.biclosed", "discopy.closed.monoidal"), name)
    return Unpickler(io.BytesIO(data)).load()


def test_Over():
    x, y = Ty('x'), Ty('y')
    assert isinstance(x.over_factory(x, y), cat.Ob)
    assert not isinstance(x.over_factory(x, y), Ty)
    assert x.over(y) == x << y
    assert isinstance(x ** y, Ty)
    assert not isinstance((x ** y).inside[0], Ty)
    assert isinstance(x << y, Ty)
    assert not isinstance((x << y).inside[0], Ty)
    assert (x << y).inside == (Over(x, y), )
    assert repr(Over(x, y))\
        == "closed.monoidal.Over(closed.monoidal.Ty(closed.monoidal.Wire('x')), "\
           "closed.monoidal.Ty(closed.monoidal.Wire('y')))"
    assert {Over(x, y): 42}[Over(x, y)] == 42
    assert Over(x, y) != Under(x, y)


def test_exponential_name_is_lazy():
    x, y = Ty('x'), Ty('y')
    for exp in (Over(x, y), Under(x, y)):
        assert "name" not in vars(exp) and exp.name == str(exp)


def test_Under():
    x, y = Ty('x'), Ty('y')
    assert isinstance(y.under_factory(y, x), cat.Ob)
    assert not isinstance(y.under_factory(y, x), Ty)
    assert y.under(x) == x >> y
    assert isinstance(x >> y, Ty)
    assert not isinstance((x >> y).inside[0], Ty)
    assert (x >> y).inside == (Under(y, x), )
    assert repr(Under(x, y))\
        == "closed.monoidal.Under(closed.monoidal.Ty(closed.monoidal.Wire('x')), "\
           "closed.monoidal.Ty(closed.monoidal.Wire('y')))"
    assert {Under(x, y): 42}[Under(x, y)] == 42
    assert Under(x, y) != Over(x, y)


def test_Term():
    x, y = Ty('x'), Ty('y')
    assert isinstance((x << y).inside[0], cat.Ob)
    assert not isinstance((x << y).inside[0], Ty)
    f, g = (x << y)("f"), (y >> x)("g")
    a = y("a")

    assert isinstance(f, TermBase)
    assert f(a).cod == x
    assert f(a).eval() == f.eval() @ a.eval() >> Eval(x << y)
    assert a(g, left=True).cod == x
    assert a(g, left=True).eval() == a.eval() @ g.eval() >> Eval(y >> x)

    var = Variable('var', y)
    assert Lambda(var, f(var)).cod == x << y
    assert Lambda(var, var(g, left=True), left=True).cod == y >> x


def test_Term_str():
    X, Y = Ty('X'), Ty('Y')
    f, g = (Y << X)("f"), (X >> Y)("g")
    x, y = X("x"), Variable("y", X)
    assert str(f(x)) == "(Y << X)('f')(X('x'))"
    assert str(x(g, left=True)) == "X('x')((X >> Y)('g'), left=True)"
    assert str(X(lambda y: f(y))) == "X(lambda y: (Y << X)('f')(y))"
    assert str(f(y)) == "(Y << X)('f')(y)"


def test_Term_linear_planar():
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f = (x << y)("f")
    fvar = Variable('fvar', x << y)
    gvar = Variable('gvar', y >> x)
    h = ((x << y) << y)("h")
    var = Variable('var', y)

    with raises(ValueError):
        h(var)(var)
    with raises(ValueError):
        z(lambda u, left=True: f(var))
    with raises(ValueError):
        Lambda(var, var(gvar, left=True))
    with raises(ValueError):
        Lambda(var, fvar(var), left=True)

    eta_over = Lambda(var, fvar(var))
    eta_under = Lambda(var, var(gvar, left=True), left=True)
    assert (eta_over.dom, eta_over.cod) == (x << y, x << y)
    assert (eta_under.dom, eta_under.cod) == (y >> x, y >> x)


def test_Ty_call_errors():
    x = Ty('x')
    with raises(NotImplementedError):
        x(lambda u, left=1: u)
    with raises(NotImplementedError):
        x(lambda u, v: u)
    with raises(ValueError):
        x(42)


def test_Term_context_order_and_composite_abstraction():
    X, Y, Z = map(Ty, "XYZ")
    x = Variable("x", X)
    f, g = Variable("f", X >> Y), Variable("g", Y << X)

    assert g(x).freevars == [g, x]
    assert g(x).dom == (Y << X) @ X
    assert x(f, left=True).freevars == [x, f]
    assert x(f, left=True).dom == X @ (X >> Y)

    XY, var = X @ Y, Variable("var", X @ Y)
    over, under = Variable("over", Z << XY), Variable("under", XY >> Z)
    abstractions = [
        Lambda(var, over(var)),
        Lambda(var, var(under, left=True), left=True)]
    assert [term.dom for term in abstractions] == [over.cod, under.cod]
    for term in abstractions:
        assert (term.eval().dom, term.eval().cod) == (term.dom, term.cod)


def test_Term_Functor():
    x, y = Ty('x'), Ty('y')
    f, a = (y << x)("f"), x("a")
    g, b = (y << x)("g"), x("b")
    var = Variable("v", x)
    F = Functor(ob_map={x: x, y: y}, ar_map={f: g, a: b})

    assert F(f(a)) == g(b)
    assert F(var) == var
    assert F(Lambda(var, f(var))) == Lambda(var, g(var))

    h, k = (x >> y)("h"), (x >> y)("k")
    G = Functor(ob_map={x: x, y: y}, ar_map={h: k, a: b})
    assert G(a(h, left=True)) == b(k, left=True)

    H = Functor(ob_map={x: x}, ar_map={}, cod=CMap)
    assert H(var) == CMap.id(x)


def test_then():
    X, Y, Z = map(Ty, "XYZ")
    y = Variable('y', Y)
    f, g = (X << Y)('f'), ((Z << Y) << X)('g')
    composite = f(y) >> X(lambda x: Y(lambda y: g(x)(y)))
    assert composite.freevars == [y] and composite.var.name == "y_"
    with raises(AxiomError):
        f(y) >> (Y @ Y)(lambda x: x)
    with raises(AxiomError):
        f(y) >> X(lambda x: ((Z << X) << Y)('h')(Variable('w', Y))(x))


def test_Abstraction_eval():
    x, y = Ty('x'), Ty('y')
    f, g = (y << x)("f"), (x >> y)("g")
    kappa = f.eval() @ Id(x) >> Diagram.ev(y, x, left=True)
    left_kappa = Id(x) @ g.eval() >> Diagram.ev(y, x, left=False)
    assert x(lambda v: f(v)).eval() == kappa
    assert x(lambda v, left=True: v(g, left=True)).eval() == left_kappa
    assert Ty()(lambda: x(lambda v: f(v))).eval() == kappa.curry(left=True)
    assert Ty()(lambda: x(lambda v, left=True: v(g, left=True))).eval()\
        == left_kappa.curry(left=False)


def test_Application_freevars_order():
    """The free variables of a term are ordered like the wires of its dom."""
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    a, b = Variable('a', y), Variable('b', x)
    func = a((y >> (z << x))("h"), left=True)

    under = b((x >> (y >> z))("k"), left=True)
    for term in [func(b), a(under, left=True)]:
        assert term.dom == Ty().tensor(*[var.cod for var in term.freevars])
        assert term.freevars == [a, b]


def test_Application_of_a_non_function():
    v, w = Variable('v', Ty('x')), Variable('w', Ty('y'))
    with raises(TypeError, match="Expected v to have an exponential type"):
        Application(v, w)


def test_Abstraction_well_typed():
    """Lambda agrees with eval on both dom and cod, nesting included."""
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    a, b = Variable('a', y), Variable('b', x)
    term = a((y >> (z << x))("h"), left=True)(b)

    inner = Lambda(b, term)
    assert (inner.dom, inner.cod) == (y, z << x)
    outer = Lambda(a, inner, left=True)
    assert (outer.dom, outer.cod) == (Ty(), y >> (z << x))
    for abstraction in [inner, outer]:
        evaluated = abstraction.eval()
        assert (evaluated.dom, evaluated.cod) == (abstraction.dom,
                                                  abstraction.cod)

    with raises(ValueError):
        Lambda(a, term)


def test_to_rigid():
    from discopy import rigid

    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    diagram = Id(x << y) @ f >> Diagram.ev(x, y, left=True)
    assert Diagram.to_rigid(x) == rigid.Ty('x')
    x_, y_ = rigid.Ty('x'), rigid.Ty('y')
    f_ = rigid.Box('f', x_, y_)
    assert Diagram.to_rigid(diagram)\
        == rigid.Id(x_ @ y_.l) @ f_ >> rigid.Id(x_) @ rigid.Cup(y_.l, y_)
    assert Box('f', x, y, data=42).to_rigid().data == 42


def test_to_rigid_evaluates_terms():
    from discopy import rigid

    x, y = Ty('x'), Ty('y')
    f, a = (y << x)('f'), x('a')
    x_, y_ = rigid.Ty('x'), rigid.Ty('y')
    f_ = rigid.Box('f', rigid.Ty(), y_ @ x_.l)
    a_ = rigid.Box('a', rigid.Ty(), x_)
    assert f(a).eval().to_rigid()\
        == f_ >> y_ @ x_.l @ a_ >> y_ @ rigid.Cup(x_.l, x_)


def test_alpha_eq():
    X, Y = Ty("X"), Ty("Y")
    f, g, h = (Y << X)("f"), (X >> Y)("g"), ((Y << X) << X)("h")
    x, y = Variable("x", X), Variable("y", X)
    assert X(lambda x: f(x)).alpha_eq(X(lambda y: f(y)), X(lambda z: f(z)))
    assert not X(lambda x: f(x)).alpha_eq(X(lambda y: f(y)), f(x))
    assert f(x).alpha_eq(f(x)) and not f(x).alpha_eq(f(y))
    assert X(lambda x, left=True: x(g, left=True)).alpha_eq(
        X(lambda y, left=True: y(g, left=True)))
    assert not X(lambda x: f(x)).alpha_eq(
        X(lambda x, left=True: x(g, left=True)))
    assert not X(lambda x: x).alpha_eq(Y(lambda y: y))
    assert X(lambda x: X(lambda y: h(x)(y))).alpha_eq(
        X(lambda y: X(lambda x: h(y)(x))))
    assert not X(lambda x: X(lambda y: h(x)(y))).alpha_eq(
        X(lambda x: X(lambda y: ((Y << X) << X)("h_")(x)(y))))


def test_equality_reads_the_data_of_constants():
    X, Y = Ty("X"), Ty("Y")
    x = Variable("x", X)
    f, g = Constant("f", Y << X, data=1), Constant("f", Y << X, data=2)
    assert str(f(x)) == str(g(x)) and f(x) != g(x)
    assert X(lambda x: f(x)) != X(lambda x: g(x))


def test_constant_of_a_coloured_type():
    white = monoidal.Colour("white")
    x = Ty(Wire("x", dom=white, cod=white))
    assert x.constant_factory("f", x).dom == Ty.id(white)


def test_alpha_eq_under_restores_the_scopes():
    X, Y = Ty("X"), Ty("Y")
    f, x = (Y << X)("f"), Variable("x", X)
    scopes = [{x: 0}, {}]
    assert X(lambda x: f(x)).alpha_eq_under(
        scopes, [X(lambda y: f(y))], depth=1)
    assert scopes == [{x: 0}, {}]


def test_alpha_completeness():
    X, Y = Ty("X"), Ty("Y")
    shape, other = (Y << X, [8, 0, 0], [X]), [8, 1, 0]
    build = Canonical[TermBase].build
    assert TermBase.alpha_completeness(build(shape, None, "yz"))
    assert TermBase.alpha_completeness(build(shape, other, "yz"))
    first, second, canonical, _ = build(shape, other, "yz")
    assert first != second and not TermBase.alpha_completeness(
        Canonical[TermBase]([first, second, canonical, canonical]))


def test_related():
    X, Y = Ty("X"), Ty("Y")
    shape = (Y << X, [8, 0, 0], [X])
    first, second, canonical, _ = Canonical[TermBase].build(
        shape, [8, 1, 0], "yz")
    terms = Related[TermBase]((first, canonical, second))
    assert TermBase.symmetry(terms) and TermBase.transitivity(terms)
    assert not TermBase.transitivity(
        Related[TermBase]((first, second, canonical)))
    assert TermBase.equivalent(first, canonical)
    assert not TermBase.equivalent(first, second)


def test_generate():
    X, Y, Z = Ty("X"), Ty("Y"), Ty("Z")
    term = TermBase.generate(Y << X, [8, 0, 0], [X], "xy")
    assert term == Ty()(lambda: X(lambda x0: (Y << X)("c0")(x0)))
    assert term.alpha_eq(TermBase.generate(Y << X, [8, 0, 0], [X], "z"))
    spine = TermBase.generate((Z << Y) << X, [8, 8], [X], "x")
    assert spine == Ty()(lambda: X(
        lambda x0: Y(lambda x1: ((Z << Y) << X)("c0")(x0)(x1))))
    assert spine.alpha_eq(TermBase.generate((Z << Y) << X, [8, 8], [X], "yz"))


def test_Sampler():
    X, Y = Ty("X"), Ty("Y")
    x0, x1 = Variable("x0", X), Variable("x1", Y)
    sampler = Sampler(TermBase, iter([]), [X], "x")
    assert sampler.spine(Y, (x0, x1)) == ((Y << Y) << X)("c0")(x0)(x1)
    assert sampler.variable(X) == Variable("v1", X)
    assert sampler.bound(1, Y) == x1 and sampler.choose("abc") == "a"
    assert [leaf() for leaf in sampler.leaves(X, (x0, ), True)] == [x0]
    assert sampler.leaves(Y, (x0, ), True) == []
    assert len(sampler.splits(Constraints((x0, ), (x1, )))) == 5
    split = sampler.split(Y, Constraints(extra=False), Constraints(), False)
    assert isinstance(split(), Application)
    assert Sampler(TermBase, iter([1]), [X], "x").term(Y) == Variable("v0", Y)


@mark.slow
def test_deep_terms():
    X, limit = Ty("X"), sys.getrecursionlimit()
    sys.setrecursionlimit(100_000)
    try:
        term = TermBase.generate(X, [2, 0, 0] * 6000, [X], "x")
        assert term.alpha_eq(TermBase.generate(X, [2, 0, 0] * 6000, [X], "y"))
    finally:
        sys.setrecursionlimit(limit)
    depth = 0
    while isinstance(term, Application):
        depth, term = depth + 1, term.argument
    assert depth == 6000


def test_mapping_preserves_binding_and_lexical_boundaries():
    from discopy import closed
    X, Y, Z = map(closed.markov.Ty, "XYZ")
    x, y = closed.markov.Variable("v", X), closed.markov.Variable("v", Y)
    f = (X >> (Y >> X))("f")
    g = (Z >> (Z >> Z))("g")
    F = closed.markov.Functor({X: Z, Y: Z}, {f: g})
    term = closed.markov.Lambda(x, f(x)(y))
    assert closed.markov.Functor.id()(term) == term
    assert closed.markov.Functor.id()(f(x)(y)) == f(x)(y)
    image = F(term)
    assert len(image.freevars) == 1 and image.dom == Z
    assert image.var != image.freevars[0]
    assert len(F(f(x)(y)).freevars) == 2
    a = X("a")
    for bad in [closed.markov.Variable("v", Z), closed.markov.Box("bad", Z, Z)]:
        with raises(AxiomError):
            closed.markov.Functor({X: Z}, {a: bad})(a)
    unit = closed.markov.Ty()
    with raises(AxiomError):
        closed.markov.Functor({X: unit}, {a: closed.markov.Variable("v", unit)})(a)


def test_transparency():
    x, y = Ty('x'), Ty('y')
    curry = Box('f', x @ y, x).curry
    v, f, g = Variable('v', x), (y << x)('f'), (x >> y)('g')
    for box in [Eval(x << y), Eval(y >> x, left=False),
                curry(), curry(left=False), Constant('c', x), v, f(v),
                v(g, left=True), x(lambda u: f(u)),
                x(lambda u, left=True: u(g, left=True))]:
        assert eval(repr(box), {"closed": closed, "monoidal": monoidal})\
            == box
        assert loads(dumps(box)) == box


def test_repr_of_constants_keeps_their_data():
    env = {"closed": closed}
    for mod in (closed.monoidal, closed.markov):
        x = mod.Ty('x')
        f, c = mod.Constant('f', x << x, data=1), mod.Constant('c', x, data=3)
        for term in (c, f(c)):
            assert eval(repr(term), env) == term


def test_Wire_reads_back_main():
    """ The objects of a biclosed type are biclosed wires, and the plain
    monoidal ones of dumps, pickles and printed text from before read back as
    such, in categorial types too. """
    from discopy.lambek import categorial
    x = Ty('x')
    assert Ty(Wire('x')) == x == Ty(cat.Ob('x')) and type(x.inside[0]) is Wire
    assert eval("closed.monoidal.Ty(monoidal.Wire('x'))") == x
    wire = '{"factory": "monoidal.Wire", "name": "x"}'
    assert loads('{"factory": "closed.monoidal.Ty", "inside": [' + wire + ']}') == x
    assert loads('{"factory": "lambek.categorial.Ty", "inside": ['
                 + wire + ']}') == categorial.Ty('x')
    assert loads_renamed(
        b'\x80\x04\x95\xab\x00\x00\x00\x00\x00\x00\x00\x8c\x10discopy.bicl'
        b'osed\x94\x8c\x02Ty\x94\x93\x94)\x81\x94}\x94(\x8c\x03dom\x94\x8c'
        b'\x10discopy.monoidal\x94\x8c\x06Colour\x94\x93\x94)\x81\x94}\x94'
        b'(\x8c\x04name\x94\x8c\x04none\x94\x8c\x05label\x94Nub\x8c\x03cod'
        b'\x94h\t\x8c\x06inside\x94h\x06\x8c\x04Wire\x94\x93\x94)\x81\x94}'
        b'\x94(\x8c\tis_dagger\x94\x89h\x05h\th\x0eh\th\x0b\x8c\x01x\x94ub'
        b'\x85\x94h\x0bh\x01ub.') == x
    from discopy import closed, rigid
    red, blue = monoidal.Colour('red'), monoidal.Colour('blue')
    assert Ty(monoidal.Wire('x', red, red)) == Ty(Wire('x', red, red))
    for atom in (monoidal.Wire('x', red, blue), rigid.Wire('x', z=1)):
        assert Ty(atom).inside == (atom, )
    with raises(TypeError):
        closed.markov.Ty(monoidal.Wire('x'))


def test_the_empty_type_of_a_colour_reads_back():
    """ `Ty.id(colour)` prints as itself rather than as the uncoloured empty
    type, which the repr of `monoidal.Ty` already said and this one hid,
    see #636. """
    black = monoidal.Colour('black')
    unit = Ty.id(black)
    assert repr(unit) == "closed.monoidal.Ty.id(monoidal.Colour('black'))"
    assert eval(repr(unit), {"closed": closed, "monoidal": monoidal})\
        == unit != Ty()
    assert repr(Ty()) == "closed.monoidal.Ty()"


def test_rigid_type_is_biclosed():
    """ A rigid type is a biclosed type, its atoms are rigid wires. """
    from discopy import closed, rigid
    x, y = rigid.Ty('x'), rigid.Ty('y')
    f = rigid.Box('f', x, y)
    assert f.to_rigid() == f
    assert closed.markov.Ty.from_biclosed(x) == closed.markov.Ty('x')
    assert Functor.id(Diagram)(x) == x  # a type of a higher level, next#703


def test_pow_is_over():
    """ The exponential ``**`` is the default one, ``<<``, at every level with
    exponentials, so that the identity functor is the identity on a diagram
    written with it, built by hand or read back from a dump of main. """
    import json
    from discopy import rigid
    from discopy.lambek import categorial, pregroup
    for module in (closed.monoidal, rigid, pregroup, categorial):
        x, y = module.Ty('x'), module.Ty('y')
        assert x ** y == x << y
    x, y = Ty('x'), Ty('y')
    assert str(x ** y) == "(x << y)" and Ty(Exp(x, y)) == x ** y

    def atom(name):
        return {"factory": "closed.monoidal.Ty",
                "inside": [{"factory": "monoidal.Wire", "name": name}]}
    old = loads(json.dumps({"factory": "closed.monoidal.Eval", "left": True, "x": {
        "factory": "closed.monoidal.Ty", "inside": [{
            "factory": "closed.monoidal.Exp", "base": atom("x"),
            "exponent": atom("y")}]}}))
    F, g = Functor.id(Diagram), Box('g', x, x ** y)
    for diagram in (g @ y >> Eval(x ** y), g @ y >> old):
        assert F(diagram) == diagram == g @ y >> Eval(x << y)


def test_pow_reads_back_main_at_its_level():
    """ An exponential of no side is the ``over`` of the level of its base,
    built by hand or read back from a pickle of main, as is the name of its
    evaluation. """
    import base64
    import zlib
    from discopy.lambek import categorial
    x, y = categorial.Ty('x'), categorial.Ty('y')
    assert categorial.Ty(Exp(x, y)) == x ** y == x << y
    old = loads_renamed(zlib.decompress(base64.b64decode(
        "eJyFULtLw0AY7yNttT6og2JEsZstQukqdNRN4iI4hrvcmTtMciGXlGQo6FBRuM3P"
        "/9dLm6ahGbzpvsfv9b0bv7etxuopk3DpiDCbeMjH9G3ioJi6IuLIA9W758iNkA8/"
        "MP6ABYxUmwgfWEO1nrOyyTqWajuCgKW6PJCc0HzDeJrTaAs0MJK63yshrG+xAzXY"
        "qGPueEJSAsp44RHdAve5tAlyXU32vYYpI0A+BdVMIcFLYCbrJljt0TQUAQ3imgg7"
        "LerzgoCZqplVsOVAf68/N80+O6ka9EUgOMmv0nlEWTXaMRYplbaI7DgLqVyFf5jr"
        "zfJAFzVLR0U90CKX7KrioAxkePQ1hi9t9jBnG6XD2WyYjfWBCIoRWCtMjXi6m4Dd"
        "LNdR/9vdnZ5tnCR4yu4SPPkDcwPHWA==")))
    new = categorial.Eval(x ** y)
    F = categorial.Functor.id(categorial.Diagram)
    assert old == new == F(old)


def test_Eval_on_the_wrong_side():
    x, y = Ty('x'), Ty('y')
    for exp, left in ((x << y, False), (y >> x, True)):
        with raises(AxiomError):
            Eval(exp, left=left)


def test_unit_exponential():
    """ An exponential of the unit is its base, so that currying no wire and
    evaluating at the unit are the identity, which converts to a map. """
    x, y = Ty('x'), Ty('y')
    assert x ** Ty() == x << Ty() == Ty() >> x == x
    f = Box('f', x, y)
    assert f.curry(0) == f == f.curry(0, left=False)
    assert Diagram.ev(x, Ty()) == Id(x) == Diagram.ev(x, Ty(), left=False)
    assert f.curry(0).to_map().to_diagram() == f


def test_Curry_dagger():
    x = Ty('x')
    with raises(AxiomError):
        Box('f', x @ x, x).curry().dagger()


def test_Curry_too_many_wires():
    x, z = Ty('x'), Ty('z')
    for n in (-1, 2):
        for left in (True, False):
            with raises(AxiomError):
                Curry(Box('f', x, z), n, left)


def test_Curry_to_drawing():
    x = Ty('x')
    f = Box('f', x @ x @ x, x)
    for n in range(4):
        for left in (True, False):
            curry = f.curry(n, left=left)
            drawing = curry.to_drawing()
            assert (len(drawing.dom), len(drawing.cod))\
                == (len(curry.dom), len(curry.cod))


def test_Curry_of_no_wire_maps_as_its_argument():
    x, y, z = map(Ty, "xyz")
    f = Box('f', x @ y, z)
    for left in (True, False):
        curry = Curry(f, 0, left=left)
        assert Functor.id(Diagram)(curry) == f
        assert curry.to_map() == f.to_map()


def test_structural_boxes():
    from discopy.testable import assert_structural_boxes
    assert_structural_boxes(Diagram)


def test_Functor_identity_respects_codomain():
    from discopy import drawing
    from discopy.lambek import categorial
    from discopy.utils import identity

    X = Ty('X')
    k = X(lambda x: x)
    assert Functor(identity, identity)(k) == k
    assert Functor.id()(k) == k
    assert isinstance(
        Functor(identity, identity, cod=drawing.Drawing)(k), drawing.Drawing)
    assert Functor(identity, identity, cod=categorial.Diagram)(k)\
        == categorial.Id(categorial.Ty('X'))
    with raises(TypeError):
        Functor(identity, identity, cod=closed.markov.Diagram)(k)
    assert Functor(identity, identity, cod=closed.markov.Diagram)(
        Variable('x', Ty())) == closed.markov.Id(closed.markov.Ty())


def test_Functor_term_vs_diagram_without_constants():
    from discopy import rigid

    X, Y = Ty('X'), Ty('Y')
    f = (Y << X)('f')
    k, kf = X(lambda x: x), X(lambda x: f(x))

    F = Functor(lambda ob: ob, lambda box: box, cod=Diagram)
    assert F(k) == Id(X) and isinstance(F(k), Diagram)
    assert F(kf) == kf.eval() and isinstance(F(kf), Diagram)

    G = Functor({X: X, Y: Y}, {f: Box('g', Ty(), Y << X)}, cod=Diagram)
    assert G(k) == Id(X) and isinstance(G(k), Diagram)
    assert isinstance(G(kf), Diagram)

    H = Functor({X: Y, Y: X}, {f: (X << Y)('g')}, cod=Diagram)
    assert H(k) == Y(lambda x: x) and isinstance(H(k), Kappa)
    assert H(kf) == Y(lambda x: (X << Y)('g')(x))

    assert closed.markov.TermBase.from_biclosed(k)\
        == closed.markov.Ty('X')(lambda x: x)

    R = Functor({X: rigid.Ty('X')}, {}, cod=rigid.Diagram)
    assert R(k) == rigid.Id(rigid.Ty('X'))

    S = Functor({X: closed.symmetric.Ty('X')}, {},
                cod=closed.symmetric.Diagram)
    assert S(k) == closed.symmetric.Id(closed.symmetric.Ty('X'))


def test_then_with_non_term_raises_type_error():
    X = Ty('X')
    k = X(lambda x: x)
    for bad in (Id(X), 42):
        with raises(TypeError):
            _ = k >> bad
        with raises(TypeError):
            _ = bad >> k
        with raises(TypeError):
            _ = k << bad
        with raises(TypeError):
            _ = bad << k


def test_Variable_casts_cod():
    from discopy import feedback
    from discopy.lambek import abstract, categorial

    assert Variable('a', monoidal.Ty('x')) == Variable('a', Ty('x'))
    with raises(TypeError):
        Variable('a', feedback.Ty('x'))
    with raises(TypeError):
        closed.markov.Variable('a', feedback.Ty('x'))
    with raises(TypeError):
        closed.markov.Variable('a', Ty('x'))
    with raises(TypeError):
        abstract.Variable('a', feedback.Ty('x'))
    with raises(TypeError):
        categorial.Variable('a', feedback.Ty('x'))


