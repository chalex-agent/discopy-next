`biproduct.Functor` checks `issubclass(self.cod, BiproductCategory)` before
calling `self.cod.matrix` and otherwise dispatches through `copy`/`merge`
and `cofunction >> function` (fixing `.to_map()` and functors into
`frobenius.Diagram` and other non-biproduct codomains); `biproduct.Paths`
rejects booleans, negatives and non-integer falsy values in `cast`, returns
`NotImplemented` on invalid operand types and validates before multiplying
empty sums; `biproduct.Diagram.to_paths` handles boxes with unhashable
`data` and returns `Paths` entries consistently; and `biproduct` and
`feedback.biproduct` plumbing boxes (`Matrix`, `Copy`, `Discard`, `Merge`,
`Noise`) define `strategy` overrides.
