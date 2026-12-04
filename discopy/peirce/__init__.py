"""
Peirce's existential graphs as two-coloured string diagrams, see
:cite:t:`BonchiEtAl24`: the white region is :class:`~discopy.tensor.Tensor`
of ``bool`` as it is, the black region its elementwise negation, and a cut is
where the colour changes.

A :class:`~discopy.peirce.formula.Formula` is compiled to such a diagram, see
:meth:`~discopy.peirce.formula.Formula.to_diagram`, and a diagram reads back
as a formula, see :meth:`~discopy.peirce.alpha.Diagram.to_formula`.

Example
-------
``Exists(X)(lambda x: P(x) & ~Q(x))``, some ``P`` is not ``Q``, is a line of
identity out of nothing, copied to ``P`` and to ``Q`` inside a cut:

>>> from discopy.peirce.formula import Sort, Prop, Exists
>>> X = Sort("X")
>>> P, Q = (X >> Prop)("P"), (X >> Prop)("Q")
>>> formula = Exists(X)(lambda x: P(x) & ~Q(x))
>>> diagram = formula.to_diagram()
>>> print(diagram)
Spider(0, 1, X) >> Spider(1, 2, X) >> P @ X >> ~Q
>>> print(diagram.to_formula())
Exists(X)(lambda x0: P(x0) & ~Q(x0))
>>> diagram.draw(doctest="docs/_static/peirce/exists.svg")

.. image:: /_static/peirce/exists.svg
    :align: center
"""

from discopy.peirce import alpha, beta, formula

__all__ = ["alpha", "beta", "formula"]
