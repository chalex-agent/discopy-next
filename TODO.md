> The Function/Cofunction names in discopy are backwards relative to the maths, and I want them swapped. No deprecated aliases: a clean rename.
>
> The free comarkov category on one object is FinSet: comarkov plumbing n -> m sends input i to output cofunc[i], which is a plain function n -> m. The free Markov category on one object is FinSet^op: Markov plumbing has output i read input func[i], which is a function m -> n, i.e. a cofunction. The swap originates in `discopy/python/finset.py`, whose `Function` is documented as "read backwards", an arrow of FinSet^op.
>
> Rename together:
> - `python.finset.Function` -> `Cofunction` (the FinSet^op arrow; check how `op.Comarkov[finset.Function]` is used to represent FinSet, and whether a forward finset `Function` should now exist so comarkov holds it directly instead of via op)
> - `markov.Function` -> `markov.Cofunction`
> - `comarkov.Cofunction` -> `comarkov.Function`
> - the matching factories (`function_factory` <-> `cofunction_factory`), `from_function` <-> `from_cofunction`, the `.func` / `.cofunc` attributes, `abc.MarkovCategory.function` / `abc.ComarkovCategory.cofunction`, serialisation keys in `to_tree`/`from_tree`, docstrings, docs pages, drawing doctest paths (docs/_static/markov/function.svg etc.), and every other module that uses them (frobenius, feedback, closed, dataflow, linear, hypergraph, functors, tests).
>
> Do not keep the old names as aliases. Make the docstrings state the convention plainly: in a comarkov category plumbing is a function, in a Markov category it is a cofunction. Run the full test suite including doctests and lint. Do the work yourself; do not create another thread.

- [ ] `python.finset.Function` -> `Cofunction`, FinSet kept as `op.Comarkov[Cofunction]`
- [ ] `markov.Function` -> `Cofunction`, `comarkov.Cofunction` -> `Function`, at every level
- [ ] factories, `from_*`, `abc` methods, attributes, tree keys, doctest images
- [ ] docstrings state the convention
- [ ] changelog fragment
- [ ] unit tests, doctests and lint
