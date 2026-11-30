`discopy.neural.boolean`: boolean circuits as networks, XOR, AND and parity
boxes with their reverse derivatives over Z₂, the brute-force `rdiff` of a
black box and the lookup-table model of Wilson and Zanasi's *Reverse
Derivative Ascent*, which `Network.to_lens` and `Learner.descent(rate=True)`
train; `neural.network.add` sums gradients, by XOR over booleans, in
`Lens.copy` and `Lens.descent`
([next#818](https://github.com/rel-int/discopy-next/pull/818)).
