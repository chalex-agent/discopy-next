"""
The corpus of :class:`discopy.frobenius.Diagram`, aimed at what its strategy
draws rarely: a wiring, as a hypergraph decodes to, inside a feedback, whose
string reads back the layers of the wiring in another order, see
``frobenius.Diagram.str_transparency``.
"""

from discopy.frobenius import Box, Cospan, Diagram, Layer, Ty

x = Ty('a')
f, g = Box('f', x, x), Box('g', x, x)
wiring = Diagram(inside=(
    Layer(Cospan(x @ x.delay() @ x.delay() @ x, [0, 1, 2], [3, 3, 0])),
    Layer(Ty(), f, x @ x),
    Layer(Ty(), Cospan(x @ x, [0, 1], [1]), Ty(), g, Ty()),
    Layer(Cospan(x @ x @ x @ x, [0, 1], [2, 3, 0]))),
    dom=x @ x.delay() @ x.delay(), cod=x @ x @ x)

CORPUS = {Diagram: {
    "str_transparency": {
        "a wiring of a layer of two boxes in two feedbacks":
            lambda: {"term": wiring.feedback().feedback()},
    },
}}
