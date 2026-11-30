"""
The corpus of :class:`discopy.feedback.closed.symmetric.Diagram`, aimed at
what its strategy draws rarely: the curry of a trace and a delayed
evaluation, whose maps do not agree with their hypergraphs, see
``feedback.closed.symmetric.Diagram.map_agreement``.
"""

from discopy.feedback.closed.symmetric import Box, Diagram, Eval, Ty

x = Ty('a')
f = Box('f', x @ x @ x, x @ x @ x)

CORPUS = {Diagram: {
    "map_agreement": {
        "the curry of a left trace":
            lambda: {"f": f.trace(left=True).curry(1, left=True)},
        "a delayed evaluation":
            lambda: {"f": Eval(x >> x, left=False).delay()},
    },
}}
