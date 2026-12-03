# -*- coding: utf-8 -*-

import pickle

import numpy as np

from hypothesis import find
from pytest import raises

from discopy import closed, monoidal, symmetric
from discopy.cat import *
from discopy.monoidal import *
from discopy.drawing import spiral
from discopy.utils import AxiomError, dumps, from_tree, loads


def test_Ty():
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    assert Ty.ob is Colour and Ty.ar is Ty
    assert isinstance(x, cat.FreeCategory)
    assert not isinstance(x, DaggerCategory) and issubclass(
        Diagram, DaggerCategory)
    assert isinstance(x, cat.Ob) and not isinstance(x, Wire)
    assert x @ y != y @ x
    assert x.then(y) == x @ y  # >> is overridden by closed exponentials.
    assert x @ Ty() == x == Ty() @ x
    assert (x @ y) @ z == x @ y @ z == x @ (y @ z)


def test_coloured_Ty():
    red, green, blue = map(Colour, ("red", "green", "blue"))
    x = Ty(Wire("x", red, green))
    y = Ty(Wire("y", green, blue))
    path = x @ y

    assert Ty() == Ty.id() == Ty.id(None) and Ty().dom is None
    with raises(TypeError):
        Colour()
    assert path.dom == red and path.cod == blue
    assert Ty.id(red) >> path == path == path >> Ty.id(blue)
    assert path[:0] == Ty.id(red)
    assert path[1:1] == Ty.id(green)
    assert path[len(path):] == Ty.id(blue)
    assert path[::-1].dom == blue and path[::-1].cod == red
    assert path[::-1][::-1] == path

    with raises(AxiomError):
        y @ x
    with raises(AxiomError):
        Ty(Wire("x", red, green), Wire("z", blue, red))


def test_Ty_of_a_colour_is_a_type_error():
    with raises(TypeError, match="Expected monoidal.Wire, got monoidal."
                                 "Colour instead."):
        Ty(Colour("red"))


def test_Colour_label():
    plain = Colour("cornflowerblue")
    labelled = Colour("cornflowerblue", label="Function")
    # The label names the region for the legend but is ignored for identity,
    # so regions with the same fill colour still merge.
    assert labelled.legend_label == "Function" and plain.legend_label == \
        "cornflowerblue"
    assert labelled == plain and hash(labelled) == hash(plain)
    assert from_tree(labelled.to_tree()) == labelled
    assert repr(labelled) == "monoidal.Colour('cornflowerblue', label='Function')"


def test_coloured_Ty_power_and_steps():
    red, green = map(Colour, ("red", "green"))
    loop = Ty(Wire("x", red, red))
    assert loop ** 0 == Ty.id(red)
    assert loop ** 2 == loop @ loop
    assert (loop @ loop @ loop)[::2] == loop @ loop
    with raises(AxiomError):
        Ty(Wire("y", red, green)) ** 2


def test_coloured_Ty_tree_and_legacy_tree():
    red, green = map(Colour, ("red", "green"))
    typ = Ty(Wire("x", red, green))
    assert from_tree(typ.to_tree()) == typ
    assert from_tree(Ty.id(red).to_tree()) == Ty.id(red)
    legacy = {
        'factory': 'monoidal.Ty',
        'inside': [{'factory': 'cat.Ob', 'name': 'x'}]}
    assert from_tree(legacy) == Ty('x')


def test_Diagram_rejects_boxless_layer():
    """ A layer with no box is an internal transient of :meth:`Layer.tensor`,
    never a layer of a diagram: the identity is the empty sequence. """
    x = Ty('x')
    with raises(ValueError):
        Diagram(inside=(Layer(Ty(), normalise=False), ), dom=Ty(), cod=Ty())
    with raises(ValueError):
        Diagram(inside=(Layer(x, normalise=False), ), dom=x, cod=x)
    assert Diagram.id(Ty()).inside == () == Id(x).inside[:0]
    assert Layer(x, normalise=False).boxes == []
    assert (x @ Box('f', x, x)).inside[0].boxes


def test_composition_never_emits_a_boxless_layer():
    """ ``then``, ``tensor`` and ``normal_form`` build their layers with
    ``_scan=False``, so the constructor cannot catch a boxless one: these are
    the paths that have to be checked by hand. """
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f, g, h = Box('f', x, y), Box('g', y, z), Box('h', z, x)
    interchanger = f @ Id(z) >> Id(y) @ h
    diagrams = [
        f >> g, f >> g >> h, f >> f.dagger(), (f >> g).dagger(),
        f @ g, g @ f, f @ g @ h, f.tensor(), f.tensor(g, h),
        x @ f, f @ x, Ty() @ f, f @ Ty(), Id(Ty()) @ f, f @ Id(Ty()),
        Id(x) @ f, f @ Id(y), Id(Ty()) >> Id(Ty()),
        interchanger, interchanger.normal_form(), interchanger.foliation(),
        interchanger.interchange(0, 1),
        (f @ Id(z) >> Id(y) @ h).normal_form().dagger(),
    ]
    for diagram in diagrams:
        assert all(layer.boxes for layer in diagram.inside), repr(diagram)


def test_Ty_init():
    assert list(Ty('x', 'y', 'z')) == [Ty('x'), Ty('y'), Ty('z')]


def test_init_iterator():
    x = Ty('x')
    h = Box('h', x, x)
    assert Diagram(iter(h.inside * 2), x, x) == h >> h
    assert Ty(inside=iter(['x', 'y'])) == Ty('x', 'y')
    assert Dim(inside=iter([2, 3])) == Dim(2, 3)


def test_Ty_eq():
    assert Ty('x') != 'x'


def test_Ty_repr():
    assert repr(Ty('x', 'y'))\
        == "monoidal.Ty(monoidal.Wire('x'), monoidal.Wire('y'))"


def test_Wire_repr():
    from discopy import cat, monoidal
    env = {"cat": cat, "monoidal": monoidal}
    wires = [Wire('x'), Wire('x', Colour('red'), Colour('blue'))]
    for wire in wires + [wire.dagger() for wire in wires]:
        assert eval(repr(wire), env).to_tree() == wire.to_tree()
    assert repr(Wire('x')) == "monoidal.Wire('x')"
    assert eval("monoidal.Ty(cat.Ob('x'))", env) == Ty('x')


def test_Ty_str():
    assert str(Ty('x')) == 'x'
    assert str(Ty()) == 'Ty()'
    assert str(Ty("")) == 'Ty("")'
    assert str(Ty()) != str(Ty(""))
    assert str(Ty("x", "")) == 'x @ Ty("")'


def test_Ty_getitem():
    assert Ty('x', 'y', 'z')[:1] == Ty('x')


def test_Ty_generator():
    x = Ty('x')
    assert x.is_generator and x.generator == Wire('x')
    assert not (x @ x).is_generator and (x @ x).generator is None
    assert not Ty().is_generator and Ty().generator is None


def test_Ty_pow():
    assert Ty('x') ** 42 == Ty('x') ** 21 @ Ty('x') ** 21
    with raises(TypeError) as err:
        Ty('x') ** Ty('y')


def test_pow_takes_index():
    from discopy import abc
    two = abc.Nat(2)
    assert Ty('x') ** two == Ty('x', 'x') and Nat(3) ** two == Nat(6)
    assert List[int](2, 3) ** two == List[int](2, 3, 2, 3)
    for power in (2.0, "2"):
        with raises(TypeError):
            Ty('x') ** power


def test_abc_Nat_hash():
    from discopy import abc
    assert {abc.Nat(2), abc.Nat(2), abc.Nat(3)} == {abc.Nat(2), abc.Nat(3)}


def test_Nat_init():
    assert list(Nat(0)) == []
    assert all(len(Nat(n)) == n for n in range(5))


def test_Nat_is_natural():
    from discopy import abc
    for natural in (abc.Nat, Nat):
        with raises(ValueError, match="natural number, got -1"):
            natural(-1)
    with raises(TypeError):
        abc.Nat(1.5)
    assert abc.Nat(np.int64(2)) == abc.Nat(2)


def test_Dim_is_positive():
    with raises(ValueError, match="positive dimension, got 0"):
        Dim(2, 0)


def test_Nat_tensor():
    assert Nat(2) @ Nat(3) @ Nat(7) == Nat(12) == Nat(2).tensor(Nat(3), Nat(7))
    with raises(TypeError) as err:
        Nat(2) @ Ty('x')


def test_Nat_repr():
    assert repr((Nat(0), Nat(1))) == "(monoidal.Nat(0), monoidal.Nat(1))"


def test_Nat_hash():
    assert hash(Nat(0)) == hash(Nat(0)) != hash(Nat(1))


def test_Nat_to_tree():
    assert Nat(0).to_tree() == {'factory': 'monoidal.Nat', 'n': 0}
    assert Nat.from_tree(Nat(0).to_tree()) == Nat(0)


def test_Dim_to_tree():
    assert Dim(2, 3).to_tree() == {
        'factory': 'monoidal.Dim', 'inside': [2, 3]}
    for dim in (Dim(1), Dim(2), Dim(2, 3, 5)):
        assert from_tree(dim.to_tree()) == dim


def test_Nat_str():
    assert str(Nat(2 * 3 * 7)) == "Nat(42)"


def test_Nat_getitem():
    assert Nat(42)[2: 4] == Nat(2)
    assert all(Nat(42)[i] == Nat(1) for i in range(42))


def test_Nat_sequence_protocol():
    assert len(Nat(3)) == 3
    assert list(Nat(3)) == 3 * [Nat(1)]
    assert Nat(3)[:1] == Nat(1)


def test_Nat_identity_and_dagger():
    assert Nat(0) @ Nat(3) == Nat(3) == Nat(3) @ Nat(0)
    assert Nat.id() == Nat(0) == Nat.id(Nat(0))
    assert Nat(3)[::-1] == Nat(3)
    assert Nat(3).dagger() == Nat(3)


def test_Dim_identity_and_slicing():
    # Dim(1) is the monoidal unit, dropped on tensor.
    assert Dim(1) @ Dim(2, 3) == Dim(2, 3) == Dim(2, 3) @ Dim(1)
    assert Dim(2) @ Dim(3, 4) == Dim(2, 3, 4)
    # Slicing and indexing return Dim.
    assert Dim(2, 3, 4)[:2] == Dim(2, 3)
    assert Dim(2, 3, 4)[1] == Dim(3)
    assert Dim(2, 3, 4)[1:] == Dim(3, 4)
    # Reversing reverses the factors.
    assert Dim(2, 3, 4)[::-1] == Dim(4, 3, 2)
    # The tree of a dimension reads back, the unit included.
    assert loads(dumps(Dim(2, 3))) == Dim(2, 3)
    assert loads(dumps(Dim())) == Dim() == Dim(1)


def test_Layer_init():
    with raises(TypeError):
        Layer(1, 2, 3, 4)
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f, g = Box('f', x, y), Box('g', y, z)
    assert Layer(x, f, y, z, z).boxes_or_types == (x, f, y @ z @ z)
    layer = Layer(x, f, y, g, z)
    assert layer.dagger() == Layer(x, f[::-1], y, g[::-1], z)
    assert layer.free_symbols == set()
    assert Layer(Ty(), f, Ty(), g, Ty()).boxes_or_types == (f, g)


def test_Layer_getitem():
    f = Box('f', 'x', 'x')
    layer = Layer(Ty(), f, Ty())
    assert layer[0] == f and layer.boxes_or_types == (f, )


def test_Layer_legacy_serialisation():
    f = Box('f', 'x', 'y')
    factory = Layer(f).to_tree()['factory']
    tree = dict(
        factory=factory,
        inside=[Ty().to_tree(), f.to_tree(), Ty().to_tree()])
    assert from_tree(tree).boxes_or_types == (f, )

    legacy = Layer(f)
    legacy.boxes_or_types = (Ty(), f, Ty())
    assert legacy.name == "Ty() @ f @ Ty()"
    restored = pickle.loads(pickle.dumps(legacy))
    assert restored == Layer(f)
    assert restored.boxes_or_types == (f, )
    assert restored.name == Layer(f).name == "f"


def test_Layer_coloured_units():
    red, green = map(Colour, ("red", "green"))
    x = Ty(Wire("x", red, green))
    f = Box("f", x, x)
    layer = Layer(x[:0], f, x[len(x):])

    assert layer.boxes_or_types == (f, )
    assert x[:0] @ layer == layer == layer @ x[len(x):]
    with raises(AxiomError):
        Ty.id(green) @ layer
    with raises(AxiomError):
        layer @ Ty.id(red)
    with raises(AxiomError):
        Layer(Ty.id(green), f)


def test_Layer_has_no_identity():
    x = Ty('x')
    f = Box('f', x, x)

    with raises(ValueError):
        Layer.id()
    with raises(ValueError):
        Layer.id(x)
    with raises(ValueError):
        Layer(Ty())

    assert Ty() @ Layer(f) == Layer(f) == Layer(f) @ Ty()
    assert not [t for t in (x @ Layer(f)).boxes_or_types
                if isinstance(t, Ty) and not t]


def test_Layer_does_not_compose():
    x, y, z = map(Ty, "xyz")
    f, g = Box('f', x, y), Box('g', y, z)

    with raises(AxiomError, match="Compose diagrams, not layers: f >> g."):
        Layer(f) >> Layer(g)
    with raises(AxiomError, match="Compose diagrams, not layers"):
        Layer(g) << Layer(f)
    with raises(AxiomError, match="Compose diagrams, not layers"):
        Layer(f) >> (cat.Arrow.id(y) >> Layer(g))
    with raises(AxiomError, match="Compose diagrams, not layers"):
        cat.Arrow.id(x) >> Layer(f) >> Layer(g)
    with raises(AxiomError, match="Compose diagrams, not layers"):
        Layer(g) << (cat.Arrow.id(x) >> Layer(f))
    with raises(TypeError):
        Layer(f) >> 1
    with raises(TypeError):
        Layer(f) >> g
    assert cat.Box('h', x, x) >> Layer(f) == cat.Arrow(
        (cat.Box('h', x, x), Layer(f)), x, y)
    assert Diagram((Layer(f), Layer(g)), x, z) == f >> g
    assert (Layer(f) >> cat.Arrow.id(y)) == cat.Arrow.id(x) >> Layer(f)
    assert Layer(f).then().inside == (Layer(f), )


def test_Layer_unit():
    x = Ty('x')
    f = Box('f', x, x)
    red, green = map(Colour, ("red", "green"))
    coloured = Ty(Wire('w', red, green))
    layer = Layer(coloured[:0], Box('c', coloured, coloured), coloured[1:])

    assert Layer.unit() == Ty() == Ty.unit()
    assert Layer.unit() @ Layer(f) == Layer(f) == Layer(f) @ Layer.unit()
    assert Layer.unit(red) @ layer == layer == layer @ Layer.unit(green)
    with raises(AxiomError):
        Layer.unit(green) @ layer
    with raises(ValueError):
        Layer()


def test_Layer_tensor():
    x, y, z = map(Ty, "xyz")
    f, g = Box('f', x, y), Box('g', y, z)
    left, right = Layer(f, y), Layer(z, g)

    assert (left @ right).boxes_or_types == (f, y @ z, g)
    assert left.tensor(right) == left @ right
    assert Layer(f).tensor(y) == Layer(f) @ y == Layer(f, y)
    assert len((left @ right).boxes_or_types)\
        == len(left.boxes_or_types) + len(right.boxes_or_types) - 1
    assert (Layer(f) @ Layer(g)).boxes_or_types == (f, g)
    assert (Layer(x, f) @ Layer(g) @ Layer(g, y)).boxes_or_types\
        == (x, f, g, g, y)
    assert Layer(x, f) @ g == Layer(x, f, g)
    assert x @ Layer(f) == Layer(x, f)
    red, green = map(Colour, ("red", "green"))
    coloured = Box('c', Ty(Wire('w', red, green)), Ty(Wire('w', red, green)))
    with raises(AxiomError):
        Layer(coloured) @ Layer(coloured)
    assert Layer.normalise((Ty(), x, f, y, z)) == (x, f, y @ z)


def test_Diagram_init():
    with raises(TypeError) as err:
        Diagram((), 1, Ty('x'))
    with raises(TypeError) as err:
        Diagram((), Ty('x'), 1)
    with raises(TypeError) as err:
        Diagram((1, ), Ty('x'), Ty('x'))


def test_Diagram_eq():
    assert Diagram((), Ty('x'), Ty('x')) != Ty('x')
    assert Diagram((), Ty('x'), Ty('x')) == Id(Ty('x'))


def whiskered(layers):
    """ Each layer of one box, as the whiskered box. """
    for layer in layers:
        (box, offset), = layer.boxes_and_offsets
        yield layer.dom[:offset] @ box @ layer.dom[offset + len(box.dom):]


def test_Diagram_iter():
    x, y = Ty('x'), Ty('y')
    f0, f1 = Box('f0', x, y), Box('f1', y, y)
    g0 = Box('g', y @ y, x)
    g1 = g0.dagger()
    d = (f0 >> f1) @ Id(y @ x) >> g0 @ g1 >> f0 @ g0
    assert Id(x @ y @ x).then(*whiskered(d)) == d


def test_Diagram_getitem():
    x, y = Ty('x'), Ty('y')
    f0, f1, g = Box('f0', x, y), Box('f1', y, y), Box('g', y @ y, x)
    diagram = f0 @ Id(y @ x)\
        >> f1 @ Id(y @ x)\
        >> g @ Id(x)\
        >> Id(x) @ g.dagger()\
        >> f0 @ Id(y @ y)\
        >> Id(y) @ g
    assert diagram[:] == diagram
    assert diagram[::-1] == diagram.dagger()
    with raises(TypeError):
        diagram["Alice"]
    layers = list(whiskered(diagram.inside))
    for depth, layer in enumerate(layers):
        assert diagram[depth] == layer
        assert diagram[-depth] == layers[-depth]
        assert diagram[depth:depth] == Id(layer.dom)
        assert diagram[depth:] == Id(layer.dom).then(*layers[depth:])
        assert diagram[:depth] == Id(diagram.dom).then(*layers[:depth])
        assert diagram[depth: depth + 2]\
            == Id(layer.dom).then(*layers[depth: depth + 2])


def test_Diagram_offsets():
    assert Diagram((), Ty('x'), Ty('x')).offsets == []
    x = Ty('x')
    f, g = Box('f', x, x @ x), Box('g', x, x)
    layer = Layer(Ty(), f, Ty(), g, Ty())
    diagram = Diagram((layer,), layer.dom, layer.cod)
    assert layer.boxes_and_offsets == [(f, 0), (g, 2)]
    assert diagram.offsets == [0, 2]


def test_Diagram_hash():
    assert {Id(Ty('x')): 42}[Id(Ty('x'))] == 42


def test_Diagram_str():
    x, y, z, w = Ty('x'), Ty('y'), Ty('z'), Ty('w')
    assert str(Diagram((), x, x)) == "Id(x)"
    f0, f1 = Box('f0', x, y), Box('f1', z, w)
    assert str(Diagram((Layer(f0), ), x, y)) == "f0"
    assert str(f0 @ Id(z) >> Id(y) @ f1) == "f0 @ z >> y @ f1"
    assert str(f0 @ Id(z) >> Id(y) @ f1) == "f0 @ z >> y @ f1"


def test_Diagram_matmul():
    assert Id(Ty('x')) @ Id(Ty('y')) == Id(Ty('x', 'y'))
    assert Id(Ty('x')) @ Id(Ty('y')) == Id(Ty('x')).tensor(Id(Ty('y')))


def test_Diagram_interchange():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    d = f @ f.dagger()
    # The preconditions come first, in order: the indices then the layers.
    folded = (d >> d.dagger()).foliation()
    with raises(IndexError):
        folded.interchange(0, 2)
    for i, j in [(0, 1), (0, 0)]:
        with raises(NotImplementedError):
            folded.interchange(i, j)
    # Interchange needs one box per layer, not three components: a layer with
    # plumbing on one side only holds two, and still interchanges.
    assert [len(layer.boxes_or_types) for layer in d.inside] == [2, 2]
    assert [len(layer.boxes) for layer in d.inside] == [1, 1]
    assert d.interchange(0, 0) == f @ Id(y) >> Id(y) @ f.dagger()
    assert d.interchange(0, 1) == Id(x) @ f.dagger() >> f @ Id(x)
    assert (d >> d.dagger()).interchange(0, 2) ==\
        Id(x) @ f.dagger() >> Id(x) @ f >> f @ Id(y) >> f.dagger() @ Id(y)
    cup, cap = Box('cup', x @ x, Ty()), Box('cap', Ty(), x @ x)
    assert (cup >> cap).interchange(0, 1) == cap @ Id(x @ x) >> Id(x @ x) @ cup
    assert (cup >> cap).interchange(0, 1, left=True) ==\
        Id(x @ x) @ cap >> cup @ Id(x @ x)
    f0, f1 = Box('f0', x, y), Box('f1', y, x)
    d = f0 @ Id(y) >> f1 @ f1 >> Id(x) @ f0
    with raises(IndexError):
        d.interchange(42, 43)
    with raises(AxiomError) as err:
        d.interchange(0, 2)
    assert str(err.value) == messages.INTERCHANGER_ERROR.format(f0, f1)
    assert d.interchange(2, 0) == Id(x) @ f1 >> f0 @ Id(x) >> f1 @ f0


def test_Diagram_size():
    x, y, z = map(Wire, "xyz")
    f, g = Box('f', x, y), Box('g', y, z)
    assert Id(x).size == 0
    assert f.size == 1
    assert (f >> g).size == 2
    assert (f >> g).bubble().size == 3

    a, b, c, d = map(Ty, "abcd")
    diagram = (
        Box('f', a, b) @ Box('g', c, d)).foliation()
    assert len(diagram) == 1 and diagram.size == 2


def test_Diagram_width():
    x = Ty('x')
    f = Box('f', x, x @ x)
    assert Id().width == 0 and Id(x @ x).width == 2
    assert f.width == (f >> f.dagger()).width == 2


def test_Bubble_dagger():
    """
    Bubbling and daggering do not commute, see #467: a tensor bubble counts
    `is_dagger` in its array, so a bubble equal to the bubble of a dagger
    would be sent to an unequal image and a functor would not be well
    defined on bubbles.
    """
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    assert f.bubble().dagger() != f.dagger().bubble()
    assert f.bubble().dagger().dagger() == f.bubble()


def test_Bubble_every_level():
    from discopy import (
        spacial, feedback, braided, balanced, symmetric, markov, comarkov,
        closed, rigid, pivotal, ribbon, compact, frobenius)
    from discopy.lambek import pregroup, categorial, abstract
    for module in (
            spacial, feedback, braided, balanced, symmetric, markov,
            comarkov, closed.monoidal, closed.symmetric, closed.markov,
            rigid, pivotal, ribbon, compact, frobenius, pregroup, categorial,
            abstract):
        x, y = module.Ty('x'), module.Ty('y')
        bubble = module.Box('f', x, y).bubble(name="N")
        assert type(bubble) is module.Box and bubble.args, module
        diagram = bubble >> module.Box('h', y, y)
        assert isinstance(diagram, module.Diagram) and diagram.cod == y
        assert module.Functor.id(module.Diagram)(diagram) == diagram
        assert loads(dumps(diagram)) == diagram


def test_Bubble_data():
    f = Box('f', Ty('x'), Ty('y'))
    bubble = f.bubble(data=42, is_dagger=True)
    for b in (bubble, from_tree(bubble.to_tree()), loads(dumps(bubble))):
        assert b == bubble and (b.data, b.is_dagger) == (42, True)
    assert (bubble.dagger().data, bubble.dagger().is_dagger) == (42, False)
    named = f.bubble(name="b", method="frame")
    for b in (from_tree(named.to_tree()), loads(dumps(named))):
        assert b == named and (b.name, b.method) == ("b", "frame")
    assert "method" not in bubble.to_tree() and not bubble.to_tree()["name"]
    from discopy import monoidal
    assert (eval(repr(bubble)).data, eval(repr(bubble)).is_dagger) == (42, True)


def test_Bubble_identity_Functor():
    f = Box('f', Ty('x'), Ty('y'))
    bubble = f.bubble(name="N", drawing_name="L", draw_as_frame=True,
                      data=42, is_dagger=True)
    image = Functor.id(Diagram)(bubble)
    assert image == bubble and (image.drawing_name, image.draw_as_frame)\
        == ("L", True) and (image.data, image.is_dagger) == (42, True)


def test_Box_globularity():
    red, green, blue = map(Colour, ("red", "green", "blue"))
    x, y = Ty(Wire("x", red, green)), Ty(Wire("y", red, green))
    assert Box("f", x, y)[::-1][::-1] == Box("f", x, y)
    with raises(AxiomError):
        Box("f", x, Ty(Wire("z", red, blue)))


def test_Diagram_substitute():
    x = Ty("x")
    f, g, h = Box("f", x @ x @ x, x @ x), Box("g", x, x), Box("h", x @ x, x)
    inside, outside = f >> g @ g, f @ x >> x @ h
    index_of_the_box = 0
    result = outside.substitute(index_of_the_box, inside)
    assert result == inside @ x >> x @ h
    assert (f @ h).foliation().substitute(0, inside)\
        == inside @ x @ x >> x @ x @ h


def test_Diagram_normalize():
    x, y = Ty('x'), Ty('y')
    f0, f1 = Box('f0', x, y), Box('f1', y, x)
    assert list((f0 >> f1).normalize()) == []


def test_Diagram_normal_form():
    assert Id(Ty()).normal_form() == Id(Ty())
    assert Id(Ty('x', 'y')).normal_form() == Id(Ty('x', 'y'))
    s0, s1 = Box('s0', Ty(), Ty()), Box('s1', Ty(), Ty())
    with raises(NotImplementedError) as err:
        (s0 >> s1).normal_form()
    assert str(err.value) == messages.NOT_CONNECTED.format(s0 >> s1)
    x, y = Ty('x'), Ty('y')
    f0, f1 = Box('f0', x, y), Box('f1', y, x)
    assert f0.normal_form() == f0
    assert (f0 >> f1).normal_form() == f0 >> f1
    assert (Id(x) @ f1 >> f0 @ Id(x)).normal_form() == f0 @ f1
    assert (f0 @ f1).normal_form(left=True) == Id(x) @ f1 >> f0 @ Id(x)


def test_locations():
    x = Ty('x')
    io, mem = (Box(n, x, x, locations={n}) for n in ("io", "mem"))
    both, pure = Box('both', x, x, locations={'io', 'mem'}), Box('a', x, x)
    assert pure.is_central and not (pure @ io).is_central
    assert InterchangeEquation(io @ x >> x @ mem, x @ mem >> io @ x)
    assert not InterchangeEquation(io @ x >> x @ both, x @ both >> io @ x)
    with raises(AxiomError):
        (io @ x >> x @ both).interchange(0, 1)
    assert (x @ both >> io @ x).foliation() == x @ both >> io @ x
    assert (io @ x >> x @ both).foliation() == io @ x >> x @ both
    assert len((io @ x >> x @ mem).foliation()) == 1
    diagram = (x @ x @ io >> both @ x @ x >> x @ pure @ x
               >> x @ mem @ x >> io @ x @ x)
    orbit = InterchangeEquation.orbit(diagram)
    assert len(orbit) > 4
    for left in (False, True):
        forms = {other.normal_form(left=left) for other in orbit}
        assert len(forms) == 1 and forms.pop() in orbit
    assert from_tree(both.to_tree()) == both != Box('both', x, x)
    from_generator = Box('f', x, x, locations=iter(['io']))
    assert from_tree(from_generator.to_tree()) == io.rebuild(name='f')
    assert both.dagger().locations == both.locations
    with raises(TypeError):
        from_tree(io.to_tree() | {'locations': 'io'})
    assert hash(both) == hash(Box('both', x, x, locations=['mem', 'io']))
    assert eval(repr(both), vars(monoidal) | {'monoidal': monoidal}) == both
    assert loads(dumps(diagram)) == diagram
    assert pickle.loads(pickle.dumps(diagram)) == diagram
    first, then = io @ x >> x @ both, x @ both >> io @ x
    assert first.to_hypergraph() != then.to_hypergraph()
    assert first.to_map() != then.to_map()
    assert (io @ x >> x @ pure).to_hypergraph()\
        == (x @ pure >> io @ x).to_hypergraph()
    assert diagram.to_hypergraph().to_diagram().to_hypergraph()\
        == diagram.to_hypergraph()
    assert Diagram.disjoint_interchange(pure, io)
    assert Diagram.disjoint_interchange(io, mem)
    assert Diagram.disjoint_interchange(io, both)
    scalar = Box('s', Ty(), Ty(), locations={'io'})
    assert Diagram.disjoint_interchange(scalar, scalar)
    from discopy import symmetric
    with raises(NotImplementedError):
        symmetric.Diagram.strategy(locations=True)


def test_Diagram_normal_form_foliated():
    x, y = Ty('x'), Ty('y')
    f, g = Box('f', x, y), Box('g', y, x)
    diagram = f @ g >> g @ f
    assert diagram.foliation().normal_form() == diagram.normal_form()
    assert diagram.foliation().normal_form(left=True)\
        == diagram.normal_form(left=True)


def test_normalize_reads_each_layer_once_per_sweep(monkeypatch):
    x = Ty('x')
    diagram = Id(x).then(*(10 * [Box('f', x, x)]))
    reads, boxes_and_offsets = [], Layer.boxes_and_offsets.fget
    monkeypatch.setattr(Layer, "boxes_and_offsets", property(
        lambda layer: reads.append(layer) or boxes_and_offsets(layer)))
    assert diagram.normal_form() == diagram and len(reads) == len(diagram)


def test_merge_layers_tries_each_pair_of_layers_once(monkeypatch):
    x, n = Ty('x'), 4
    fs = Id(x).then(*(Box(f'f{i}', x, x) for i in range(n)))
    gs = Id(Ty()).tensor(*(Box(f'g{i}', x, x) for i in range(n)))
    diagram = fs @ x ** n >> x @ gs
    pairs, merge = [], Layer.merge
    monkeypatch.setattr(
        Layer, "merge", lambda layer, other, *args: pairs.append(
            (layer, other)) or merge(layer, other, *args))
    assert len(diagram.merge_layers()) == n
    assert len(set(pairs)) == len(pairs)


def test_sum_foliates():
    x = Ty('x')
    f, g = Box('f', x, x), Box('g', x, x)
    assert (f + g).foliation() == (f + g).merge_layers() == f + g


def test_AxiomError():
    inside = (Layer(Box('f', Ty('x'), Ty('y'))), )
    with raises(AxiomError) as err:
        Diagram(inside, Ty('x'), Ty('x'))
    with raises(AxiomError) as err:
        Diagram(inside, Ty('y'), Ty('y'))


def test_InterchangerError():
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    f, g = Box('f', x, y), Box('g', y, z)
    with raises(AxiomError) as err:
        (f >> g).interchange(0, 1)
    assert str(err.value) == messages.INTERCHANGER_ERROR.format(f, g)


def test_spiral(n_cups=2):
    diagram = spiral(n_cups)
    unit, counit = diagram.boxes[0], diagram.boxes[n_cups + 1]
    spiral_nf = diagram.normal_form()
    assert spiral_nf.boxes[-1] == counit and spiral_nf.boxes[n_cups] == unit


def test_interchanges_to_planar_match():
    """ Every planar match of two caps in a spiral is reached from the spiral
    by interchangers alone, with no diagram passed twice. """
    diagram = spiral(3)
    cap = diagram.boxes[1]
    for match in diagram.to_map().match((cap @ cap).to_map()):
        target = match.substitute(cap @ cap)
        rewrite = diagram.interchanges_to(target)
        assert (rewrite.dom, rewrite.cod) == (diagram, target)
        passed = [diagram] + [layer.cod for layer in rewrite.inside]
        assert len(set(passed)) == len(passed)
        assert all(isinstance(step, Interchange)
                   for layer in rewrite.inside for step in layer.steps)


def test_rewrite_to_and_normalization_edge_cases():
    """ Two empty diagrams of different types are not one move apart, and a
    normaliser without a name still names its steps. """
    x, y = Ty('x'), Ty('y')
    with raises(AxiomError):
        Id(x).rewrite_to(Id(y))
    f, g = Box('f', x, x), Box('g', x, x)

    class Replace:
        def __call__(self, diagram, **params):
            yield g

    assert f.normalization(normalize=Replace()).inside[0].name == "Replace"


def test_Id_init():
    assert Id(Ty('x')) == Diagram.id(Ty('x'))


def test_Id_repr():
    assert repr(Id(Ty('x')))\
        == "monoidal.Diagram.id(monoidal.Ty(monoidal.Wire('x')))"


def test_Id_str():
    assert str(Id(Ty('x'))) == "Id(x)"


def test_Box_init():
    f = Box('f', Ty('x', 'y'), Ty('z'), data=42)
    assert (f.name, f.dom, f.cod, f.data) == ('f', Ty('x', 'y'), Ty('z'), 42)


def test_Box_hash():
    f = Box('f', Ty('x', 'y'), Ty('z'), data=42)
    assert {f: 42}[f] == 42


def test_Box_eq():
    f = Box('f', Ty('x', 'y'), Ty('z'), data=42)
    assert f == Diagram((Layer(f), ), Ty('x', 'y'), Ty('z')) and f != 'f'


def test_Functor_init():
    F = Functor({Ty('x'): Ty('y')}, {})
    assert F(Id(Ty('x'))) == Id(Ty('y'))


def test_Functor_repr():
    assert repr(Functor({Ty('x'): Ty('y')}, {})) ==\
        "monoidal.Functor("\
        "ob_map={monoidal.Ty(monoidal.Wire('x')): "\
        "monoidal.Ty(monoidal.Wire('y'))}, ar_map={})"


def test_Functor_call():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    F = Functor({x: y, y: x}, {f: f.dagger()})
    assert F(x) == y
    assert F(f) == f.dagger()
    assert F(F(f)) == f
    assert F(f >> f.dagger()) == f.dagger() >> f
    assert F(f @ f.dagger()) == f.dagger() @ Id(x) >> Id(x) @ f
    with raises(TypeError) as err:
        F(F)


def test_Nat_Functor():
    class NatDiagram(Diagram):
        ob = Nat

    G = Functor(lambda x: x @ x, lambda f: f, cod=NatDiagram)
    assert G(Nat(2)) == Nat(4)
    assert Functor(lambda x: x, lambda f: f, cod=NatDiagram)(Nat(2)) == Nat(2)


def test_Nat_Functor_list_ob():
    class ListDiagram(Diagram):
        ob = List[bool]

    F = Functor(lambda _: bool, lambda f: f, cod=ListDiagram)
    assert F(Nat(3)) == List[bool](bool, bool, bool)


def test_Functor_sum():
    x, y = Ty('x'), Ty('y')
    f, g = Box('f', x, y), Box('g', x, y)
    F = Functor(ob_map={x: y, y: x}, ar_map={f: g[::-1], g: f[::-1]})
    assert F(f + g) == F(f) + F(g)


def test_Functor_maps_a_layer_with_one_tensor(monkeypatch):
    x = Ty('x')
    boxes = [Box(f"f{i}", x, x) for i in range(9)]
    fold = x
    for box in boxes:
        fold = fold @ box
    calls, tensor = [], Diagram.tensor

    def counted(self, *others):
        calls.append(len(others))
        return tensor(self, *others)

    monkeypatch.setattr(Diagram, "tensor", counted)
    assert Functor.id(Diagram)(Layer(x, *boxes)) == fold
    assert calls == [1, 8]


def test_Functor_maps_a_layer_of_permutations_as_the_fold():
    from discopy import symmetric

    x, y, z = map(symmetric.Ty, "xyz")
    f, g = symmetric.Box('f', x, x), symmetric.Box('g', z, z)
    F = symmetric.Functor(
        {x: y @ y, z: z @ z},
        {f: symmetric.Swap(y, y), g: symmetric.Swap(z, z)})
    assert all(F(box).dom == F(box.dom) and F(box).cod == F(box.cod)
               for box in (f, g))
    swaps = symmetric.Permutation(y @ y @ y @ y @ z @ z, [0, 1, 3, 2, 5, 4])
    assert F(symmetric.Layer(x, f, g)) == swaps
    assert F((x @ f @ g).foliation()) == swaps


def test_Functor_folds_a_layer_into_a_Category():
    from discopy.kleisli import multiplicative
    from discopy.kleisli.monad import Maybe

    Safe = multiplicative.Channel[Maybe]
    x = Ty('x')
    f, g = Box('f', x, x), Box('g', x, x)
    F = Functor({x: int}, {
        f: Safe(lambda n: n + 1, int, int),
        g: Safe(lambda n: 2 * n, int, int)}, cod=Safe)
    assert F(Layer(x, f, x, g))(1, 2, 3, 4) == (1, 3, 3, 8)


def test_coloured_Functor():
    red, green, blue = map(Colour, ("red", "green", "blue"))
    pink, lime, cyan = map(Colour, ("pink", "lime", "cyan"))
    x = Ty(Wire("x", red, green))
    y = Ty(Wire("y", green, blue))
    X = Ty(Wire("X", pink, lime))
    Y = Ty(Wire("Y", lime, cyan))
    F = Functor(
        {x: X, y: Y}, {},
        colour_map={red: pink, green: lime, blue: cyan})

    assert F(red) == pink
    assert F(x @ y) == X @ Y
    assert F(Ty.id(green)) == Ty.id(lime)
    assert Functor.id()(x @ y) == x @ y
    # Composing the identity with a coloured functor keeps its colours.
    assert (Functor.id() >> F)(red) == pink == (F >> Functor.id())(red)
    assert Functor.id() >> F == F == F >> Functor.id()

    red2, purple, blue2 = map(
        Colour, ("salmon", "purple", "navy"))
    U = Ty(Wire("U", red2, purple))
    V = Ty(Wire("V", purple, blue2))
    G = Functor(
        {X: U, Y: V}, {},
        colour_map={pink: red2, lime: purple, cyan: blue2})
    assert (F >> G)(x @ y) == U @ V
    assert (F >> G)(red) == red2

    bad = Functor({x: Y}, {}, colour_map={red: pink, green: lime})
    with raises(AxiomError):
        bad(x)


def test_Functor_then_unit():
    """ The identity of a subclass is a unit too (#142). """
    from discopy import symmetric
    F = Functor(lambda x: x, lambda f: f[::-1])
    unit = symmetric.Functor.id(Diagram)
    assert unit >> F == F == F >> unit


def test_Functor_then_applies_the_first_functor():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    F = Functor({x: 'y', y: 'x'}, {f: f[::-1]})
    G = Functor({x: x, y: y}, {f: f})
    assert (F >> G)(f @ x) == G(F(f @ x))


def test_coloured_Functor_repr():
    red, green = Colour("red"), Colour("green")
    x = Ty(Wire("x", red, green))
    F = Functor({x: x}, {}, colour_map={red: green, green: red})
    assert "colour_map=" in repr(F)


def test_coloured_Functor_unit():
    red, green = Colour("red"), Colour("green")
    x, s = Ty('x'), Box('s', Ty(), Ty())
    F = Functor({x: x}, {s: s}, colour_map={red: green})
    assert F(Ty()) == Ty() and F(Id(Ty())) == Id(Ty()) and F(s) == s
    assert F(Ty.id(red)) == Ty.id(green)


def test_coloured_Functor_empty_identity():
    green, lime = Colour("green"), Colour("lime")
    # Colour maps preserve the (mapped) colour of an empty identity.
    F = Functor({}, {}, colour_map={green: lime})
    assert F(Ty.id(green)) == Ty.id(lime) != Ty.id(green)


def test_coloured_Ob_dagger():
    red, green = Colour("red"), Colour("green")
    x = Wire("x", red, green)
    # Dagger swaps the boundary colours and toggles is_dagger.
    assert x.dagger() == Wire("x", green, red, is_dagger=True)
    assert x.is_dagger is False and x.dagger().is_dagger is True
    assert x.dagger().dagger() == x and x.dagger().dagger().is_dagger is False
    # Equality and hashing count is_dagger.
    assert x.dagger() != Wire("x", green, red)
    assert hash(x.dagger()) == hash(Wire("x", green, red, is_dagger=True))


def test_Functor_sends_equal_wires_to_equal_images():
    """ A daggered wire is a generator of its own, not a fresh wire with its
    colours swapped, so that a functor sends equal wires to equal images,
    however each was built: from a name or a wire, daggered or built with
    ``is_dagger=True`` (next#445). """
    red, green, pink, lime = map(Colour, ("red", "green", "pink", "lime"))
    x, y, z = Ty('x'), Ty('y'), Ty('z')
    c, d = Ty(Wire('x', red, green)), Ty(Wire('x', green, red))
    X, W = Ty(Wire('X', pink, lime)), Ty(Wire('W', lime, pink))
    F = Functor({x: y @ z, c: X, d: W}, {},
                colour_map={red: pink, green: lime})
    types = [x, x[::-1], c, c[::-1], d, d[::-1]]
    twins = [Ty(Wire('x')), Ty(Wire('x', is_dagger=True)),
             Ty(Wire('x', red, green)),
             Ty(Wire('x', green, red, is_dagger=True)),
             Ty(Wire('x', red, green, is_dagger=True))[::-1],
             Ty(Wire('x', green, red))[::-1]]
    assert all(a == b for a, b in zip(types, twins))
    for a, b in [(a, b) for a in types for b in twins if a == b]:
        assert F(a) == F(b), (a, b)
    assert len(set(types)) == len(types)
    assert F(x[::-1]) == F(x)[::-1] and F(c[::-1]) == F(c)[::-1]


def test_daggered_wire_str_reads_back():
    """ The string of a daggered wire ends in ``[::-1]``, as that of a
    daggered box does, so that it reads back to the wire and not to the
    one it daggers (next#445). """
    x, y = Ty('x'), Ty('y')
    assert str(x[::-1]) == "x[::-1]" and str(x @ y[::-1]) == "x @ y[::-1]"
    for term in (x[::-1], x @ y[::-1], (x @ y)[::-1]):
        assert Ty.str_transparency(term)
        assert Diagram.str_transparency(Diagram.id(term))


def test_daggered_Wire_str_reads_back():
    """ A wire on its own reads its string back too: ``x[::-1]`` is its
    dagger, and it is not sliced otherwise (next#445). """
    red, green = Colour('red'), Colour('green')
    for x in (Wire('x'), Wire('x', red, green)):
        assert eval(str(x.dagger()), {'x': x}) == x.dagger() == x[::-1]
        assert x[::-1][::-1] == x
    with raises(TypeError):
        Wire('x')[0]


def test_order_of_types_is_total():
    """ Of two unequal types exactly one is less than the other, even when
    their wires share a name, so that sorting does not depend on the input
    order (next#445). """
    red, green = Colour("red"), Colour("green")
    x, c = Ty('x'), Ty(Wire('x', red, green))
    types = [x, x[::-1], c, c[::-1], Ty(Wire('x', green, red)), Ty(),
             Ty.id(red), Ty.id(green), x @ x[::-1], x[::-1] @ x]
    for a, b in [(a, b) for a in types for b in types]:
        assert [a < b, a == b, b < a].count(True) == 1, (a, b)
        assert (a > b, a <= b, a >= b) == (b < a, not b < a, not a < b)
    assert sorted(types) == sorted(types[::-1])


def test_coloured_Functor_dagger():
    red, green, blue = map(Colour, ("red", "green", "blue"))
    pink, lime, cyan = map(Colour, ("pink", "lime", "cyan"))
    x = Ty(Wire("x", red, green))
    y = Ty(Wire("y", green, blue))
    X = Ty(Wire("X", pink, lime))
    Y = Ty(Wire("Y", lime, cyan))
    F = Functor(
        {x: X, y: Y}, {}, colour_map={red: pink, green: lime, blue: cyan})
    # Functors send daggered (reversed) coloured types to daggered images.
    assert F(x[::-1]) == F(x)[::-1]
    assert F((x @ y)[::-1]) == F(x @ y)[::-1]
    assert F(x[::-1][::-1]) == F(x)


def test_coloured_serialization():
    red, green, blue = map(Colour, ("red", "green", "blue"))
    x = Ty(Wire("x", red, green))
    y = Ty(Wire("y", green, blue))
    for typ in [x, x[::-1], x @ y, Ty.id(green), Ty()]:
        assert from_tree(typ.to_tree()) == typ
    # Daggered generators round-trip, keeping is_dagger.
    obj = Wire("x", red, green).dagger()
    restored = from_tree(obj.to_tree())
    assert restored == obj and restored.is_dagger is True


def test_Sum():
    x = Ty('x')
    f = Box('f', x, x)
    with raises(ValueError):
        Sum(())
    with raises(AxiomError):
        Sum((f, ), dom=Ty())
    with raises(AxiomError):
        f + Box('g', Ty(), x)
    assert Sum([f]) == f
    assert {Sum([f]): 42}[Sum([f])] == 42
    assert Id(x).then(*(3 * (f + f, ))) == sum(8 * [f >> f >> f])
    assert Id(Ty()).tensor(*(3 * (f + f, ))) == sum(8 * [f @ f @ f])


def test_Layer_merge_cup_cap():
    unit, counit = Box("unit", Ty(), 'x'), Box("counit", 'x', Ty())
    layer0, layer1 = Layer(unit), Layer(counit)
    with raises(AxiomError):
        layer0.merge(layer1)
    assert layer1.merge(layer0) == Layer(Ty(), unit, Ty(), counit, Ty())


def test_Layer_scalars():
    a, b = Box("a", Ty(), Ty()), Box("b", Ty(), Ty())
    assert Layer(a).merge(Layer(b)) == Layer(Ty(), a, Ty(), b, Ty())


def test_Diagram_from_callable():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    with raises(AxiomError):
        @Diagram.from_callable(y, x)
        def diagram(wire):
            return f(wire)
    with raises(AxiomError):
        @Diagram.from_callable(x, x)
        def diagram(wire):
            return f(wire)
    with raises(AxiomError):
        @Diagram.from_callable(x @ x, x)
        def diagram(left, right):
            return f(left, right)
    with raises(AxiomError):
        @Diagram.from_callable(x, x @ y)
        def diagram(wire):
            return wire, f(offset=0)
    with raises(TypeError):
        @Diagram.from_callable(x, y)
        def diagram(wire):
            return f(x)
    with raises(RuntimeError):
        @Diagram.from_callable(x, y)
        def diagram(wire):
            raise RuntimeError
    assert "__call__" not in vars(Diagram)


def test_List():
    from discopy import abc, monoidal

    # List[X] is a NamedGeneric on the generator type, cached like Hypergraph.
    assert List[int].generator_factory is int and List[int] is List[int]
    a, b = List[int](2, 3), List[int](4)
    assert a @ b == List[int](2, 3, 4)
    with raises(TypeError):
        a + b
    assert List[int].cast(2) == List[int].cast((2, )) == List[int](2)
    assert a ** 2 == a @ a == List[int](2, 3, 2, 3) and a ** 0 == List[int]()
    assert hash(a) == hash(List[int](2, 3)) != hash(b) and eval(repr(a)) == a

    # A list is a sequence of its sublists, the atoms are its inside.
    assert len(a) == 2 and a.inside == (2, 3)
    assert list(a) == [a[0], a[1]] == [List[int](2), List[int](3)]
    assert a[1:] == a[-1] == List[int](3) and not a[:0]
    assert a[::-1] == List[int](3, 2)
    assert List[int]() == List[int]() != List[str]("x") != List[int](2)
    with raises(IndexError):
        a[2]

    assert issubclass(List, abc.Monoid) and a.dom is a.cod is None
    assert not issubclass(Ty, List) and Ty.generator_factory is Wire
    assert all(issubclass(Ty, base)
               for base in (cat.Ob, cat.FreeCategory, abc.ColouredMonoid))
    assert Dim(2, 3)[::-1] == Dim(3, 2) and Dim(2, 3)[0] == Dim(2)
    red = monoidal.Colour('red')
    assert Ty.cast(('x', 'y')) == Ty('x', 'y') == Ty.cast(Ty('x', 'y'))
    assert eval(repr(Ty.id(red))) == Ty.id(red)
    with raises(AxiomError):
        Ty(Wire('x', red, red), Wire('y'))


def test_coloured_diagram_has_no_hypergraph():
    red = Colour("red")
    x = Ty(Wire('x', red, red))
    for convert in (Diagram.to_hypergraph, Diagram.to_map):
        with raises(AxiomError):
            convert(Box('f', x, x))


def test_coloured_diagram_foliates():
    red = Colour("red")
    x = Ty(Wire('x', red, red))
    f, g = Box('f', x, x), Box('g', x, x)
    assert (f @ g).foliation().inside == (Layer(f, g), )
    assert (f @ g).depth() == 1 and Diagram.id(x).depth() == 0


def test_foliation_up_to_interchangers():
    from discopy import rigid, tensor
    interchangers = lambda d: d.to_staircases().normal_form(
        normalize=Diagram.normalize)
    x, y = Ty('x'), Ty('y')
    f, g, h = Box('f', x, y), Box('g', y, x), Box('h', x, x)
    a = rigid.Ty('a')
    k = rigid.Box('k', a, a)
    snake = a @ rigid.Cap(a.r, a) >> rigid.Cup(a, a.r) @ a
    for diagram in [f @ g >> g @ f, f.bubble(name="N") @ h, snake, k @ snake]:
        foliated = diagram.foliation()
        assert foliated.boxes == diagram.boxes
        assert interchangers(foliated) == interchangers(diagram)
    assert snake.foliation() == snake and len((k @ snake).foliation()) == 2
    F = tensor.Functor({a: 2}, {k: [1, 2, 3, 4]}, dom=rigid.Diagram)
    assert F((k @ snake).foliation()) == F(k @ snake)



def test_foliations_up_to_interchangers():
    from discopy import rigid
    interchangers = lambda d: d.to_staircases().normal_form(
        normalize=Diagram.normalize)
    x = Ty('x')
    f, g, h = Box('f', x, x), Box('g', x, x), Box('h', x @ x, x)
    a = rigid.Ty('a')
    snake = a @ rigid.Cap(a.r, a) >> rigid.Cup(a, a.r) @ a
    for diagram in [
            f @ g @ f >> h @ x >> f @ x >> h, f @ f @ f >> f @ f @ f,
            f.bubble(name="N") @ h, snake]:
        foliations = diagram.foliations()
        assert diagram.foliation() in foliations
        assert len(set(foliations)) == len(foliations)
        for foliation in foliations:
            assert interchangers(foliation) == interchangers(diagram)
            for upper, lower in zip(foliation.inside, foliation.inside[1:]):
                with raises(AxiomError):
                    upper.merge(lower)
    assert len((f @ f @ f >> f @ f @ f).foliations()) == 19
    assert len((f @ f @ f >> f @ f @ f).foliations(limit=5)) == 5


def test_foliations_of_states_and_effects():
    x = Ty('x')
    f, cup = Box('f', x, x), Box('cup', Ty(), x @ x)
    s, e = Box('s', Ty(), x), Box('e', x, Ty())
    assert (cup >> x @ s @ x).dependencies() == ((), (0, ))
    assert [str(d) for d in (cup >> x @ s @ x >> f @ x @ x).foliations()]\
        == ["cup >> f @ s @ x"]
    diagram = s @ s >> f @ x >> e @ e
    foliations = diagram.foliations()
    assert foliations
    for foliation in foliations:
        assert sorted(map(str, foliation.boxes)) == ["e", "e", "f", "s", "s"]
        assert (foliation.dom, foliation.cod) == (diagram.dom, diagram.cod)
        for upper, lower in zip(foliation.inside, foliation.inside[1:]):
            with raises(AxiomError):
                upper.merge(lower)


def test_foliations_of_a_state_enclosed_by_a_box():
    x = Ty('x')
    f, g = Box('f', x, x), Box('g', x, x)
    cup, s = Box('cup', Ty(), x @ x), Box('s', Ty(), x)
    diagram = cup >> f @ x >> x @ s @ x >> x @ g @ x
    assert diagram.dependencies() == ((), (0, ), (0, ), (2, ))
    assert "cup >> x @ s @ x >> f @ g @ x"\
        in [str(foliation) for foliation in diagram.foliations()]


def test_foliations_of_a_state_enclosed_after_an_effect():
    x = Ty('x')
    a, b = Box('a', Ty(), x @ x), Box('b', x, x @ x)
    e, s, g = Box('e', x, Ty()), Box('s', Ty(), x), Box('g', x, x)
    diagram = a >> b @ x >> x @ e @ x >> x @ s @ x >> x @ g @ x
    assert diagram.dependencies()[3] == (0, )
    assert "a >> x @ s @ x >> b @ g @ x >> x @ e @ x @ x"\
        in [str(foliation) for foliation in diagram.foliations()]


def test_foliations_of_a_deep_diagram():
    x = Ty('x')
    f, diagram = Box('f', x, x), Diagram.id(x)
    for _ in range(1000):
        diagram = diagram >> f
    assert diagram.foliations(limit=1) == [diagram]
    assert Diagram.id(x).foliations() == [Diagram.id(x)]
    assert list(Diagram.layerings(16 * ((), ))) == [(tuple(range(16)), )]


def test_foliations_below_an_effect_between_inputs():
    x = Ty('x')
    e, h = Box('e', x, Ty()), Box('h', x @ x, x)
    diagram = x @ e @ x >> h
    assert diagram.dependencies() == ((), (0, ))
    assert diagram.foliations() == [diagram]
    s = Box('s', Ty(), x)
    assert "x @ s @ x >> h @ e"\
        in [str(d) for d in (x @ e >> x @ s >> h).foliations()]
    f, g, k = Box('f', x, x), Box('g', x, x), Box('k', x, x)
    assert [str(d) for d in ((f >> g) @ k).foliations()]\
        == ["f @ k >> g @ x", "f @ x >> g @ k"]


def test_foliations_limit():
    f = Box('f', Ty('x'), Ty('x'))
    assert (f @ f).foliations(limit=0) == []
    assert len((f @ f).foliations(limit=1)) == 1


def test_foliations_merge_by_the_level():
    from discopy import symmetric
    p = symmetric.Permutation(symmetric.Ty('x') ** 3, [1, 2, 0])
    assert (p >> p).foliations() == [(p >> p).foliation()]

def test_box_factory():
    """ Every level with boxes of its own binds them, which a stream of boxes
    reads: the diagrams of the hierarchy, the tensors, the grammars, the
    circuits and the networks. """
    from discopy import (
        cat, monoidal, braided, balanced, symmetric, traced, markov, rigid,
        pivotal, ribbon, closed, compact, frobenius, feedback, tensor)
    from discopy.lambek import categorial, abstract, pregroup
    from discopy.quantum import circuit, zx
    from discopy.neural import network
    assert cat.Arrow.box_factory is cat.Box
    assert circuit.Circuit.box_factory is circuit.Box
    assert network.Network.box_factory is network.Box
    for module in (
            monoidal, braided, balanced, symmetric, traced, markov, rigid,
            pivotal, ribbon, closed.monoidal, closed.symmetric,
            closed.markov, compact, frobenius, feedback, tensor, categorial,
            abstract, pregroup, zx):
        assert module.Diagram.box_factory is module.Box, module


def test_decode_without_boxes_and_offsets():
    with raises(ValueError):
        Diagram.decode(Ty('x'))


def test_encode_layers():
    x, y = Ty('x'), Ty('y')
    f, g = Box('f', x, y), Box('g', x, y)
    left = f @ x >> y @ g
    right = x @ g >> f @ y
    middle = Diagram((Layer(f, g), ), x @ x, y @ y)
    assert left != right and left != middle and right != middle
    assert (f @ g).foliation() == middle
    assert middle.encode() == (x @ x, [[(f, 0), (g, 1)]])
    for diagram in (left, right, middle):
        assert Diagram.decode(*diagram.encode()) == diagram
    assert middle.to_staircases() == left
    h = Box('h', y @ y, x)
    for diagram in (f @ g >> h, x @ f @ g @ x >> x @ h @ x, h.dagger()):
        for foliated in (diagram, diagram.foliation()):
            assert Diagram.decode(*foliated.encode()) == foliated
    with raises(ValueError):
        Diagram.decode(x @ x, [[(f, 1), (g, 0)]])
    with raises(ValueError):
        Diagram.decode(x, [[]])

def test_List_repr():
    from discopy import cat, monoidal
    from discopy.python import Ty as PyTy

    assert repr(List[int](2, 3)) == "monoidal.List[int](2, 3)"
    assert repr(List[type](int, str)) == "monoidal.List[type](int, str)"
    assert repr(List[type](cat.Ob)) == "monoidal.List[type](cat.Ob)"

    assert PyTy is monoidal.List[type]
    for x in (List[int](2, 3), List[type](int, str), PyTy(int), PyTy()):
        assert eval(repr(x)) == x and eval(str(x)) == x

def test_tensor_of_sum_with_diagram():
    x = Ty('x')
    f, g = Box('f', x, x), Box('g', x, x)
    assert f.tensor(g + g, f) == (f @ g @ f) + (f @ g @ f)
    assert (f + f).tensor(g, f) == (f @ g @ f) + (f @ g @ f)


def test_Functor_and_Equation_tree():
    x, y = Ty('x'), Ty('y')
    f = Box('f', x, y)
    red, blue = Colour('red'), Colour('blue')
    F = Functor({x: y, y: x @ x}, {f: f[::-1] @ x}, colour_map={red: blue})
    assert loads(dumps(F)) == F and loads(dumps(F))(red) == blue
    assert loads(dumps(Functor({x: y}, {}))) == Functor({x: y}, {})
    with raises(TypeError, match="its colour_map is a Python callable"):
        dumps(Functor({}, {}, colour_map=lambda colour: colour))
    equation = Equation(f, f >> Id(y), space=3)
    loaded = loads(dumps(equation))
    assert type(loaded) is Equation and loaded.terms == equation.terms
    assert loaded.space == 3 and loads(dumps(Equation(f))).space == 1
    with raises(TypeError, match=r"Expected int \| float"):
        Equation.from_tree(equation.to_tree() | {'space': 'x'})
    with raises(TypeError, match=r"Expected int \| float"):
        dumps(Equation(f, f, space="x"))


def test_Equation_modulo_keeps_space():
    f = Box('f', Ty('x'), Ty('x'))
    equation = Equation(f, f, symbol="->", space=3).modulo(len)
    assert equation.space == 3 and equation.symbols == ("->", )
    assert loads(dumps(equation.modulo(None))).space == 3


def test_Equation_eq_and_repr_keep_space():
    f = Box('f', Ty('x'), Ty('x'))
    equation = Equation(f, f, symbol="->", space=2, name="e")
    assert repr(equation).endswith(", symbols=('->',), name='e', space=2)")
    assert eval(repr(equation), Diagram.environment()) == equation
    assert loads(dumps(equation)) == equation
    assert equation != Equation(f, f, symbol="->", name="e")
    assert equation != Equation(f, f, symbol="->", space=2)
    assert hash(Equation(f, f, symbol="->", space=2, name="e"))\
        == hash(equation)
    assert Equation(f, f, name="e").modulo(len).name == "e"


def test_Equation_repr_without_terms():
    for equation, expected in [
            (Equation(space=2), "monoidal.Equation(space=2)"),
            (Equation(space=2, name="e"),
             "monoidal.Equation(name='e', space=2)")]:
        assert repr(equation) == expected
        assert eval(repr(equation), Diagram.environment()) == equation


x, y, z = map(Ty, "xyz")
f, g, h = Box('f', x, y), Box('g', x, z), Box('h', y @ z, x)
a, b, c, d = (Variable(name, x) for name in "abcd")


def test_one_output():
    effect, state = Box('e', x, Ty()), Box('s', Ty(), x)
    for diagram in (f @ g, effect, Diagram.id(Ty()), Diagram.id(x @ y)):
        with raises(ValueError):
            diagram.to_term()
    with raises(ValueError):
        Variable('a', Ty())
    assert Diagram.id(x).to_term() == x(lambda x0: x0)
    assert f.to_term() == x(lambda x0: Constant(f)(x0))
    assert state.to_term() == Constant(state)


def test_pack():
    X, Y, Z = map(closed.markov.Ty, "XYZ")
    left, right = closed.markov.Box('f', X, Y), closed.markov.Box('g', X, Z)
    with raises(ValueError):
        TermBase.from_diagram(left @ right)
    diagram = left @ right >> closed.markov.Pack(Y * Z)
    term = TermBase.from_diagram(diagram)
    assert InterchangeEquation(term.eval(), diagram)
    assert term.category is closed.markov.Diagram
    assert str(term.normal_form())\
        == "(X @ X)(lambda x0, x1: Pack((Y * Z))(f(x0), g(x1)))"


def test_eval():
    k, e = Constant(Box('k', x @ y @ x, z)), Constant(Box('e', y, Ty()))
    v = Variable('v', y)
    assert Kappa((b, ), k(a, Constant(f)(b), c)).eval()\
        == x @ f @ x >> k.box
    term = let(e(v), lambda: k(a, Constant(f)(b), c), offset=2)
    assert term.freevars == [a, b, v, c]
    assert term.eval() == x @ x @ e.box @ x >> x @ f @ x >> k.box
    assert term.dom == x @ x @ y @ x and term.cod == z


def test_eval_partial_application():
    k = Constant(Box('k', x @ y @ z @ x, x))
    v, w = Variable('v', y), Variable('w', z)
    kappa = Kappa((v, w), k(a, v, w, c))
    assert kappa.stack == y @ z and kappa.eval() == k.box
    with raises(ValueError, match="outermost or bound by a let"):
        kappa(Constant(f)(b))
    with raises(ValueError, match="outermost or bound by a let"):
        Kappa((a, ), kappa)


def test_functor():
    doubling = Functor(
        {x: x @ x, y: y, z: Ty()},
        lambda box: Box(
            box.name.upper(), doubling(box.dom), doubling(box.cod)))
    k, e = Box('k', x @ y, y), Box('e', x, Ty())
    diagram = x @ f @ x >> x @ y @ e >> k
    term = diagram.to_term()
    assert InterchangeEquation(term.eval(doubling), doubling(diagram))
    assert term.normal_form().eval(doubling).dom == x ** 6


def test_symmetric():
    X = symmetric.Ty('x')
    merge = symmetric.Box('m', X @ X, X)
    diagram = symmetric.Diagram.swap(X, X) >> merge
    term = diagram.to_term()
    assert term.eval() == diagram
    assert isinstance(term.eval(), symmetric.Diagram)


def test_normal_form_interchange():
    state, k = Box('s', Ty(), x), Box('k', x @ x, y)
    diagram = f @ g @ state >> h @ x >> k
    normal_form = diagram.to_term().normal_form()
    assert str(normal_form)\
        == "(x @ x)(lambda x0, x1: k(h(f(x0), g(x1)), s))"
    steps = [step for left in (False, True)
             for step in diagram.normalize(left=left)]
    assert len({str(step) for step in steps}) > 2
    for step in steps:
        assert step.to_term() == diagram.to_term() == normal_form


def test_normal_form_keeps_several_outputs():
    copy, k = Box('copy', x, x @ x), Box('k', x @ x @ x @ x, x)
    first = copy @ x >> x @ x @ copy >> k
    second = x @ copy >> copy @ x @ x >> k
    assert first.to_hypergraph() == second.to_hypergraph()
    for diagram in (first, second):
        term = diagram.to_term()
        assert term.normal_form() == term
    assert first.to_term() != second.to_term()


def test_substitute_shifts_offset():
    k, e, m = (Constant(Box(name, dom, cod)) for name, dom, cod in [
        ('k', x @ x, x), ('e', y, Ty()), ('m', x @ x, x)])
    v, s = Variable('v', y), Constant(Box('s', Ty(), x))
    body = lambda bound: let(e(v), lambda: m(bound, d), offset=1)
    longer = let(k(a, c), body).normal_form()
    assert longer == let(e(v), lambda: m(k(a, c), d), offset=2)
    assert longer.freevars == [a, c, v, d]
    shorter = let(s, body).normal_form()
    assert shorter == let(e(v), lambda: m(s, d), offset=0)
    assert shorter.freevars == [v, d]


def test_substitute_keeps_the_side_of_a_scalar():
    k, m = Constant(Box('k', x @ x, x)), Constant(Box('m', x @ x, x))
    s = Constant(Box('s', Ty(), Ty()))
    term = let(k(a, c), lambda bound: let(s, lambda: m(bound, d), offset=1))
    normal_form = term.normal_form()
    assert normal_form == let(s, lambda: m(k(a, c), d), offset=2)
    assert InterchangeEquation(term.eval(), normal_form.eval())
    crossed = let(s, lambda: m(k(a, c), d), offset=1)
    assert crossed.eval().to_hypergraph() == term.eval().to_hypergraph()
    assert not InterchangeEquation(term.eval(), crossed.eval())
    assert TermBase.normal_form_soundness(term)


def test_interchange_equation():
    s, e = Box('s', Ty(), Ty()), Box('e', x @ x, Ty())
    cap, k = Box('cap', Ty(), x), Box('k', x @ x, y)
    assert InterchangeEquation(f @ g, f @ x >> y @ g, x @ g >> f @ z)
    assert not InterchangeEquation(f >> Box('u', y, y), f)
    assert not InterchangeEquation(s @ x, x @ s)
    assert not InterchangeEquation(x @ s @ x >> k, s @ x @ x >> k)
    assert InterchangeEquation(s @ x @ x >> k, k >> s @ y)
    assert not InterchangeEquation(s @ x @ x >> k, k >> y @ s)
    assert not InterchangeEquation(x @ s @ x >> k, k >> s @ y)
    assert InterchangeEquation(s @ x @ x >> e, e >> s, x @ x @ s >> e)
    assert not InterchangeEquation(x @ s @ x >> e, e >> s)
    assert InterchangeEquation(
        x @ s >> x @ cap >> e, x @ cap >> s @ x @ x >> e,
        x @ cap >> x @ s @ x >> e, x @ cap >> e >> s)
    assert InterchangeEquation(s @ cap >> f, cap >> f >> y @ s, cap >> s @ f)
    assert not InterchangeEquation(s @ f, f @ s)
    assert InterchangeEquation(s @ s @ x, s @ x >> s @ x)
    orbit = InterchangeEquation.orbit(f @ g @ f)
    assert len(orbit) == len(set(orbit)) == 6 and orbit[0] == f @ g @ f
    assert InterchangeEquation.orbit(f @ g @ f, x @ g @ x >> f @ z @ f)\
        == orbit[:3]
    assert len(InterchangeEquation.swaps(e >> cap, 1)) == 2
    assert not InterchangeEquation.swaps(cap >> f, 1)


def test_substitute_avoids_capture():
    m, n = Constant(Box('m', x @ x, x)), Constant(Box('n', x, x))
    term = x(lambda b: m(a, b))
    substituted = term.substitute({a: n(b)})
    assert substituted.freevars == [b]
    assert str(substituted) == "x(lambda b_: m(n(b), b_))"
    assert substituted.eval() == n.box @ x >> m.box
    assert x(lambda b: m(a, b)).substitute({c: d})\
        == x(lambda b: m(a, b))


def test_alpha():
    m = Constant(Box('m', x @ x, x))
    first = (x @ x)(lambda a, b: m(a, b))
    second = (x @ x)(lambda b, a: m(b, a))
    assert first != second and first.alpha_eq(second)
    assert not m(a, b).alpha_eq(m(b, a)) and not m(a, b).alpha_eq(a)
    assert not first.alpha_eq(m)
    assert not let(m(a, b), lambda c: c).alpha_eq(m(a, b))
    assert not Kappa((), m(a, b), 0).alpha_eq(Kappa((), m(a, b), 2))
    assert hash(first) != hash(second) and first != "first"


def test_application_errors():
    m = Constant(Box('m', x @ y, x))
    with raises(ValueError):
        m(Variable('v', y))
    with raises(ValueError):
        m(m)
    with raises(ValueError):
        m(a, Variable('v', y))(b)
    with raises(ValueError):
        Constant(Box('n', x @ x, x))(a, a)


def test_kappa_errors():
    m = Constant(Box('m', x @ x @ x, x))
    for variables, body, offset in [
            ((a, c), m(a, b, c), None), ((b, a), m(a, b), None),
            ((a, ), m(a, b, c), 1), ((d, ), m(a, b, c), None),
            ((), m(a, b, c), None), ((), m(a, b, c), 4),
            ((a, ), m(a, b), None), ((), m(a, b), 1)]:
        with raises(ValueError):
            Kappa(variables, body, offset)
    with raises(ValueError, match="Expected an offset"):
        Kappa((), m(a, b, c))
    with raises(ValueError, match="offset from 0 to 3 .* no variable .* 4"):
        Kappa((), m(a, b, c), 4)
    with raises(ValueError, match="offset 0 for the abstraction of a .* 1"):
        Kappa((a, ), m(a, b, c), 1)
    with raises(ValueError, match="nothing to join"):
        Kappa((), m(a, b), 1)
    with raises(ValueError, match="block of variables .*, got d"):
        Kappa((d, ), m(a, b, c))
    assert Kappa((b, ), m(a, b)).stack == x @ x
    with raises(ValueError, match="nothing to join"):
        Kappa((), m(a, b), 2)
    assert Kappa((a, ), m(a, b, c), 0) == Kappa((a, ), m(a, b, c))
    with raises(ValueError):
        (x @ x)(lambda a: a)


def test_laws():
    laws = (
        TermBase.eta, TermBase.reading, TermBase.normal_form_soundness,
        TermBase.normal_form_idempotence, TermBase.repr_transparency,
        TermBase.str_transparency, TermBase.serialisation)
    shapes = [
        [1, 0, 0, 2, 2, 1, 2], [1, 2, 1, 2, 2, 0, 2], [2, 2, 2, 0, 2, 1, 1],
        [0, 1, 1, 2, 1, 2, 0], [1, 1, 2, 0, 1, 1, 0, 2, 0], [2, 1, 1, 1, 0]]
    for shape in shapes:
        term = TermBase.generate(y, shape, [x, z], "ab")
        assert all(law(term) for law in laws)
        renamed = TermBase.generate(y, shape, [x, z], "c")
        assert term.alpha_eq(renamed) and term.eval() == renamed.eval()
        assert loads(dumps(term)) == term
    term = find(TermBase.strategy(), lambda term: term.stack and "let" in str(
        term))
    assert all(law(term) for law in laws)


def test_types_of_two_levels():
    from discopy import braided, comarkov, feedback, frobenius, markov
    x, y, u = Ty('x'), braided.Ty('y'), symmetric.Ty('u')
    assert x @ y == braided.Ty('x', 'y') == braided.Ty.cast(x) @ y
    assert y @ x == braided.Ty('y', 'x') and x @ x == Ty('x', 'x')
    assert braided.Ty.cast(Nat(2)) == braided.Nat(2)
    assert braided.Ty.cast(u) is u and braided.Ty.cast('x') == braided.Ty('x')
    f = braided.Box('f', x, y @ x)
    assert (f.dom, f.cod) == (braided.Ty('x'), braided.Ty('y', 'x'))
    assert x @ f == braided.Ty('x') @ f and braided.Id(x).dom == f.dom
    assert braided.Box('f', u, u).dom is u
    assert markov.Copy(u).dom == markov.Ty('u') != u
    assert markov.Copy(symmetric.Nat(1)).dom == markov.Nat(1)
    assert Nat(1) @ braided.Nat(2) == braided.Nat(3) == braided.Nat(2) @ Nat(1)
    assert type(Nat(1) @ Nat(2)) is Nat
    with raises(TypeError, match="one level above the others"):
        markov.Nat(1) @ comarkov.Nat(1)
    assert markov.Ty('x') @ u == markov.Ty('x', 'u') == u[:0] @ markov.Ty(
        'x') @ u
    with raises(TypeError, match="one level above the others, got markov.Ty"):
        markov.Ty('x') @ comarkov.Ty('y')
    incomparable = comarkov.Ty('x')
    for refuse in (lambda: markov.Ty.cast(incomparable),
                   lambda: markov.Box('f', incomparable, u),
                   lambda: markov.Diagram.id(incomparable),
                   lambda: incomparable @ markov.Box('f', u, u),
                   lambda: comarkov.Merge(markov.Ty('x'))):
        with raises(TypeError, match="got (co)?markov.Ty"):
            refuse()
    for nat in (markov.Nat, comarkov.Nat):
        assert isinstance(frobenius.Nat(2), nat)
        assert frobenius.Nat(2) @ nat(1) == frobenius.Nat(3) == nat(
            1) @ frobenius.Nat(2)
        assert nat.cast(frobenius.Nat(2)) == frobenius.Nat(2)
    assert x @ u == symmetric.Ty('x', 'u') and u @ x == symmetric.Ty('u', 'x')
    assert symmetric.Box('f', x, x).dom == symmetric.Ty('x')
    delayed = feedback.Ty('x')
    assert type(delayed.inside[0]) is not type(x.inside[0])
    assert feedback.balanced.Ty('x') @ delayed == feedback.balanced.Ty(
        'x', 'x')
    for mixed in (lambda: x @ Nat(1), lambda: Nat(1) @ x, lambda: delayed @ x,
                  lambda: x @ delayed, lambda: u @ delayed,
                  lambda: feedback.symmetric.Ty('x') @ u,
                  lambda: feedback.Box('f', x, x)):
        with raises(TypeError):
            mixed()


def test_Layer_level():
    from discopy import braided
    x, y = Ty('x'), braided.Ty('y')
    f = braided.Box('f', y, y)
    assert Layer.level(braided.Ty, braided.Box) is None
    assert Layer.level(braided.Ty) is Layer.level(Ty) is None
    assert Layer.level(braided.Nat, braided.Box) is None
    for kinds in ((Ty, braided.Box), (braided.Box, Ty), (Nat, braided.Box)):
        assert Layer.level(*kinds) is braided.Ty
    layer = Layer(x, f, x)
    assert layer == Layer(braided.Ty('x'), f, braided.Ty('x'))
    assert [type(part) for part in layer] == [braided.Ty, type(f), braided.Ty]
    assert Layer.normalise((x, f)) == (braided.Ty('x'), f)


def test_Functor_reads_a_higher_level_type_as_itself():
    """ A functor of a lower level than the types of a box reads each of them
    as itself, so that its images compose and a dict keyed on the type finds
    it (next#703). """
    from discopy import rigid, symmetric
    for x in (rigid.Ty('x'), symmetric.Ty('x')):
        f, F = Box('f', x, x), Functor.id(Diagram)
        assert F(x) == x and F(f).dom == F(f.dom) and F(f >> f) == f >> f
        assert Functor({x: Ty('y')}, {})(x @ x) == Ty('y', 'y')
    G = rigid.Functor({rigid.Ty('y'): rigid.Ty('z')}, {})
    F = Functor(lambda _: G(rigid.Wire('y')), {})  # G reads its own level
    assert F(Ty('x')) == rigid.Ty('z')


def test_box_with_args_keeps_its_drawing_name():
    f = Box('f', Ty('x'), Ty('x'))
    bubble = f.bubble(drawing_name="g")
    assert bubble[::-1].drawing_name == "g"
    assert bubble[::-1][::-1].drawing_name == "g"
    assert bubble.rebuild(drawing_name="").drawing_name == ""


def test_rebuild_keeps_a_name_derived_from_new_data():
    from pytest import importorskip
    phi = importorskip("sympy.abc").phi
    from discopy.quantum.zx import Scalar
    assert Scalar(phi).lambdify(phi)(2).drawing_name == Scalar(2).drawing_name


def test_locations_layer_disjoint():
    x = Ty('x')
    io = Box('io', x, x, locations={'io'})
    mem = Box('mem', x, x, locations={'mem'})
    both = Box('both', x, x, locations={'io', 'mem'})
    pure = Box('a', x, x)
    for bad in (
        lambda: Layer(io, both),
        lambda: Layer(io, x, both),
        lambda: Layer(io) @ Layer(both),
        lambda: Layer(io, x) @ Layer(both),
        lambda: Layer(io, x).merge(Layer(x, both)),
        lambda: Diagram.decode_layer(x @ x, [(io, 0), (both, 1)]),
    ):
        with raises(AxiomError):
            bad()
    assert Layer(io, mem).locations == {'io', 'mem'}
    assert (io @ both) == io @ x >> x @ both
    d = io @ x >> x @ both
    assert d.foliation() == d
    assert InterchangeEquation(d.foliation().dagger(), d.dagger())
    d3 = io @ x @ x >> x @ pure @ x >> x @ x @ both
    assert len(d3.foliation()) == 2
    assert InterchangeEquation(d3.foliation().dagger(), d3.dagger())


def test_locations_compound_boxes():
    from discopy import biproduct, closed, feedback, linear
    x = Ty('x')
    io = Box('io', x, x, locations={'io'})
    both = Box('both', x, x, locations={'io', 'mem'})
    pure = Box('g', x, x)
    bub = io.bubble()
    assert bub.locations == {'io'} and not bub.is_central
    assert from_tree(bub.to_tree()) == bub
    assert eval(repr(bub), vars(monoidal) | {'monoidal': monoidal}) == bub
    assert bub.dagger().dagger() == bub
    assert Functor({x: x}, {io: pure})(bub).locations == frozenset()
    bub_mem = io.bubble(locations={'mem'})
    assert bub_mem.locations == {'io', 'mem'}
    assert from_tree(bub_mem.to_tree()) == bub_mem
    assert eval(repr(bub_mem), vars(monoidal) | {'monoidal': monoidal})\
        == bub_mem
    with raises(AxiomError):
        Layer(bub, both)
    assert not InterchangeEquation(bub @ x >> x @ both, x @ both >> bub @ x)
    assert (io + pure).locations == {'io'} and not (io + pure).is_central
    assert ((io + pure) @ both).locations == {'io', 'mem'}
    bx = biproduct.Ty('x')
    bio = biproduct.Box('io', bx, bx, locations={'io'})
    bg = biproduct.Box('g', bx, bx)
    assert (bio + bg).locations == {'io'} and not (bio + bg).is_central
    fx = feedback.Ty('x')
    fh = feedback.Box('h', fx @ fx, fx @ fx, locations={'io'})
    assert fh.trace().locations == {'io'} and not fh.trace().is_central
    ffb = feedback.Box('fb', fx @ fx.delay(), fx @ fx, locations={'io'})
    assert ffb.feedback().locations == {'io'} and not ffb.feedback().is_central
    cx = closed.monoidal.Ty('x')
    ch = closed.monoidal.Box('h', cx @ cx, cx, locations={'io'})
    assert ch.curry().locations == {'io'} and not ch.curry().is_central
    lx = linear.monoidal.Ty('x')
    lb = linear.monoidal.Box('io', lx, lx, locations={'io'})
    assert lb.bang().locations == {'io'} and not lb.bang().is_central


def test_locations_place_confluent():
    x = Ty('x')
    g_io = Box('g_io', Ty(), x, locations={'io'})
    g_mem = Box('g_mem', Ty(), x, locations={'mem'})
    join = Box('join', x @ x, x)
    d_a = g_io >> x @ g_mem >> join
    d_b = d_a.interchange(0, 1)
    assert d_a != d_b
    for left in (False, True):
        assert d_a.normal_form(left=left) == d_b.normal_form(left=left)
    s = Box('s', Ty(), x)
    f_io = Box('f', x, x, locations={'io'})
    s1 = s >> x @ s >> f_io @ x >> join
    s2 = s1.interchange(0, 1)
    for left in (False, True):
        assert s1.normal_form(left=left) == s2.normal_form(left=left)
    c_io = Box('c_io', Ty(), Ty(), locations={'io'})
    c_mem = Box('c_mem', Ty(), Ty(), locations={'mem'})
    for left in (False, True):
        assert (c_io >> c_mem).normal_form(left=left)\
            == (c_mem >> c_io).normal_form(left=left)
        assert (c_io >> s).normal_form(left=left)\
            == (s >> c_io @ x).normal_form(left=left)\
            == (s >> x @ c_io).normal_form(left=left)


def test_locations_terms():
    x = Ty('x')
    io = Box('io', x, x, locations={'io'})
    mem = Box('mem', x, x, locations={'mem'})
    both = Box('both', x, x, locations={'io', 'mem'})
    h = Box('h', x @ x, x)
    d1 = io @ x >> x @ both >> h
    d2 = x @ both >> io @ x >> h
    t1, t2 = d1.to_term(), d2.to_term()
    assert t1 != t2
    assert InterchangeEquation(t1.eval(), d1)
    assert t1.eval().to_hypergraph() == d1.to_hypergraph()
    assert InterchangeEquation(t2.eval(), d2)
    assert t2.eval().to_hypergraph() == d2.to_hypergraph()
    assert InterchangeEquation(t1.normal_form().eval(), d1)
    assert t1.normal_form().eval().to_hypergraph() == d1.to_hypergraph()
    assert TermBase.normal_form_soundness(t1)
    assert TermBase.normal_form_soundness(t2)
    d3 = io @ x >> x @ mem >> h
    t3 = d3.to_term()
    assert InterchangeEquation(t3.eval(), d3)
    assert "let(" not in str(t3)
    a, b = Variable('a', x), Variable('b', x)
    split_io = Box('k', x, x @ x, locations={'io'})
    split_mem = Box('k', x, x @ x, locations={'mem'})
    merge = Box('m', x @ x, x)
    blocked = Constant(h)(
        let(Constant(split_io)(a), lambda u, v: Constant(merge)(u, v)),
        Constant(both)(b))
    assert blocked.canonical_form() == blocked
    assert InterchangeEquation(blocked.canonical_form().eval(), blocked.eval())
    lifted = Constant(h)(
        let(Constant(split_mem)(a), lambda u, v: Constant(merge)(u, v)),
        Constant(io)(b))
    assert isinstance(lifted.canonical_form(), Let)
    assert InterchangeEquation(lifted.canonical_form().eval(), lifted.eval())
    inline_blocked = let(
        Constant(io)(a), lambda u: Constant(h)(u, Constant(both)(b)))
    assert inline_blocked.normal_form() == inline_blocked
    assert inline_blocked.canonical_form() == inline_blocked
