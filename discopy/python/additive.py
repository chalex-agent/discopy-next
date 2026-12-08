# -*- coding: utf-8 -*-

"""
The category of Python functions with disjoint union as monoidal product,
i.e. the additive view :class:`~discopy.python.rig.Additive` of the rig
category of :mod:`~discopy.python.rig`, whose objects ``Ty`` are sums.

>>> X = Ty(int, str)
>>> f = Function(lambda x, tag: (x, 1 - tag), X, Ty(str, int))
>>> assert f(1, 0) == (1, 1) and (Swap(X, X) >> Merge(X)).dom == X @ X
"""

from discopy.python.rig import Additive as Function

Ty = Function.ob
Swap, Id = Function.swap, Function.id
Merge, Noise = Function.merge, Function.noise
