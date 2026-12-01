> Generate the per-level Ty and Nat from factories, delete #679's pairs

- [x] Ty.Nat a factory of monoidal.Ty, so that every level's Ty builds its Nat
- [x] Delete the hand-written Ty and Nat of every level whose ob the factory builds, keeping those that add behaviour
- [x] Checks, docs (ADR 2026-11-21, changelog), CI green
