# -*- coding: utf-8 -*-

"""
The category of Python functions with tuple as monoidal product, i.e. the
rig category :class:`~discopy.python.rig.Function` with its product ``@``.

>>> from collections.abc import Callable
>>> add = Function(lambda x, y: x + y, Ty(int, int), Ty(int))
>>> assert (add @ add)(1, 2, 3, 4) == (3, 7) and exp(int, int) == Ty(
...     Callable[[int], tuple[int]])
"""

from discopy.python.rig import Function, Ty, exp  # noqa: F401
