"""
The corpus of :class:`discopy.biproduct.Diagram`, aimed at what its strategy
draws rarely or never: noise fed into a discard, which a hypergraph keeps as
a spider with no legs and a biproduct category as the identity of the unit.
"""

from discopy.biproduct import Diagram, Discard, Noise, Ty

x = Ty("x")

CORPUS = {Diagram: {
    "hypergraph_section": {
        "noise then discard": lambda: {
            "f": Discard(x) >> Noise(x) >> Discard(x) >> Noise(x)},
    },
}}
