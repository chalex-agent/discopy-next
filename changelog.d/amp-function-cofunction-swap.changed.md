Plumbing is named after the maths, with no alias for the old names: in a
comarkov category plumbing is a function, in a Markov category a cofunction.
`markov.Function` is `markov.Cofunction`, `comarkov.Cofunction` is
`comarkov.Function` and `python.finset.Function`, the free Markov category on
one object, is `python.finset.Cofunction`, at every level (`feedback`,
`closed`, `dataflow`, `linear`, `lambek.abstract`, `neural.network`); with them
`function_factory` and `cofunction_factory`, `from_function` and
`from_cofunction`, `abc.MarkovCategory.function` and
`abc.ComarkovCategory.cofunction`, the `func` and `cofunc` attributes and
the keys of their trees swap names
([next#868](https://github.com/rel-int/discopy-next/pull/868)).
