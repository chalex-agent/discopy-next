Reproduce Wilson & Zanasi, *Reverse Derivative Ascent* (arXiv:2101.10488), through `discopy.neural`'s lens backprop (rel-int/discopy-next, next `main`). This is row 2 of the batch in wiki#244 (`content/alexis/cdl_repro.md`); read its rows on RDA, CFGBL and Backprop as Functor. CPU only, capped at $5. Do the work yourself and do not create other threads.

Plan:
1. Add Z₂ boxes (XOR, AND, copy) with reverse derivatives, a `Lens.copy` that sums in Z₂, and XOR ascent. Run all of these through `Network.to_lens`.
2. Hit Table 1: Iris 2-class 98.0%, Iris 3-class 73.3%, MNIST {0,1} 99.2%. The paper's MNIST run uses the black-box `rdiffB` of the whole circuit (§4.2.1), so model it as one box with that vjp. Iris composes through `to_lens`.
3. Train the float MNIST model of *Categorical Foundations of Gradient-Based Learning* against its Keras twin.
4. Add a Backprop-as-Functor property test: `to_lens` preserves `>>`, `@`, copy and discard on random networks (`discopy.testable`).

Library work goes to rel-int/discopy-next as PRs. Experiments and the page go in the wiki under `content/alexis/cdl_repro/`.

- [ ] `discopy.neural.boolean`: XOR, AND, parity, basis, lookup table, brute-force `rdiff`
- [ ] `Lens.copy` and `Lens.descent` sum by XOR over booleans
- [ ] Tests: safe circuit equals brute force, unsafe one does not, copy sums in Z₂
- [ ] Backprop-as-Functor property test of `to_lens`
