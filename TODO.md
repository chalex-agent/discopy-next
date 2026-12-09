> ha yeah that N=NP was a dumb decision from lambeq’s side good thing we’re getting rid of it, so it’s normal we need an extra box
> yes we need a small pass to make conjunction types explicit, add it to discopy next
> so it seems we also need the more fancy types and sentences that tests for them

- [ ] `Derivation.rule` reads backward composition `bc`, forward and backward crossed composition `fx`, `bx` and type raising `tr`
- [ ] `tree2diagram` draws `bc`, `fx`, `bx` and `tr` as the rules of `categorial.Diagram` instead of boxes
- [ ] a pass makes the types of conjunctions explicit: a conjunction that takes `X` to `X[conj]` gets `(X\X)/X`, so coordination is application
- [ ] tests: hand-built derivations of each rule, and sentences of the pretrained parser that use them
- [ ] changelog fragment, docs, checks
