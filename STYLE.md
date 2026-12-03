# Code style guide

**DisCoPy is pure.** Diagram composition should never cause side-effects, only functor application does when the codomain is effectful.

**DisCoPy is deterministic.** Even in their internal representation, data structures should not depend on sources of non-determinism (e.g. hashing).

**DisCoPy is transparent.** Printing objects (morphisms, rewrites, etc.) should be as close as possible to what a mathematician would write on the board and `eval(str(x)) == x` assuming the appropriate variables are defined e.g. `str(X @ Y) == "X @ Y"` for `X, Y = Ty("X"), Ty("Y")`. String representations are faithful `eval(repr(x)) == x`, up to elision and rounding when `x` holds arrays or floating points.

**DisCoPy has no secrets.** We avoid using private or semiprivate attributes and let the user see the internals of each data structure. We expose the interface of every subprocedure as methods that can be tested and reused.

**DisCoPy speaks for itself.** The code should be clear enough that it doesn't need comments, only documentation with links to mathematical definitions.

**DisCoPy does not show off.** If there is a simpler way to name or explain something, don't make it sound more complicated.

**DisCoPy never repeats itself.** The identity and composition of diagrams are defined once in `cat`, not in every level of the hierarchy. If there's duplicate code then you're probably working at the wrong level of abstraction.

**DisCoPy aims at never nesting.** We believe if your code goes beyond three levels deep then you're probably working at the wrong level of abstraction.

**DisCoPy has no TODOs.** Never commit a file or directory named `TODO` to main. Never leave `TODO` comments in the code: open an issue instead.

**DisCoPy cares about naming.** Classes and methods should have short descriptive names, when possible the names correspond to well-known mathematical definitions.

- objects (types, dimensions, etc.) are upper case, usually `X, Y, Z` or `X1, X2, X3`
- arrows (boxes, diagrams, etc.) are lower case, usually `f, g, h` or `f1, f2, f3`
- terms are lower case, usually `t1, t2, t3` or `e1, e2, e3` for expressions
- variables have lower cased names that match their types e.g. `x1, x2, x3: X`
- typical variable names for functors are `F, G`, categories `C, D` and transformations take Greek names `alpha, beta`

A label that is data rather than a placeholder keeps its case, e.g. `Ty("qubit")`, `Ty("bit")` or the word `"Alice"` of a sentence.

**DisCoPy is written in British English.** Prose, docstrings, comments and identifiers are spelled the British way: normalise, optimiser, colour, centre except when they come from another library e.g. matplotlib's `color` or pytest's `parametrize`.

**DisCoPy writes numpydoc.** Docstrings follow the [numpydoc](https://numpydoc.readthedocs.io/en/latest/format.html) format: a summary line, then sections such as `Parameters`, `Returns` and `Example`, each underlined with dashes, a parameter written `name : type` with its description indented below.
