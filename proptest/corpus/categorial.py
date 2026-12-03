"""
The corpus of :class:`discopy.lambek.categorial.Diagram`, aimed at what its
strategy does not draw: the crossed compositions, which have no dagger.
"""

from discopy.lambek.categorial import (
    BackwardCrossedComposition, Diagram, ForwardCrossedComposition, Ty)

x, y, z = map(Ty, "xyz")

CORPUS = {Diagram: {
    "dagger_involution_monoidal": {
        "a forward crossed composition": lambda: {
            "f": ForwardCrossedComposition(x << y, z >> y)},
        "a backward crossed composition": lambda: {
            "f": BackwardCrossedComposition(y << z, y >> x)},
    },
}}
