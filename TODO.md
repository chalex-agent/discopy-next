> Fix rel-int/discopy-next#992 on a new branch from current `main` (which has #990 merged, `356636d0`): `photonic.Swap(1, 2).delay()` keeps undelayed wires, and `photonic.Gate(np.eye(2), 2, 2, "I").delay()` raises. Follow the ADR "A box's constructor takes its fields" that #990 applied to `zx` spiders and channels: the swap should take (or derive from) its types so the structural delay can delay them, and `Gate` should take the fields a rebuild passes. Keep existing user-facing signatures working, as #990 did. Lift any proptest declaration naming #992 and check the cells it frees pass; the property matrix and test/optyx must stay green. It is a next-repo bug with the ruling already given, so no ask is needed unless you hit a genuine design choice, in which case ask once on the issue with a default and a date.

(🌙 Evening of 2026-12-09, from thread T-7d5070cb-6d3a-4dd4-8012-2455dc2de46f)

- [x] `photonic.Swap` takes the type of a mode, so its structural delay delays it
- [x] `Gate` takes the fields a rebuild passes, `dom` and `cod` as types, so its delay is built
- [x] the dagger and conjugate of a delayed gate, `HadamardBS` included, stay delayed; `repr` and trees keep the delay
- [x] lift a proptest declaration naming #992: none exists, no cell draws these boxes
- [x] changelog fragment
