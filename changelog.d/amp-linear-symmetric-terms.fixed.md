A term of `linear.symmetric` or `linear.markov` binds its variables in any
order, so `(x @ y)(lambda a, b: f(b, a))` evaluates to `Swap(x, y) >> f`
instead of raising `ValueError`, and copies or discards a variable only if it
is banged, by `Copy` and `Discard` in `linear.markov`
([next#776](https://github.com/rel-int/discopy-next/issues/776)).
