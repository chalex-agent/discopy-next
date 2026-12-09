> 1. yes, please deduplicate. could it be the other way around though? don't we have already pack/unpack to express apply in terms of __call__ instead of expressing __call__ in terms of apply?
> 2. drop the fixpoint in function.Function. what's the purpose of brent's algorithm? can't we just restore the original fixpoint behavior?
> 3. add CommutativeResiduatedMonoid, inheriting ResiduatedMonoid with the additional axiom that over and under coincide. use it in closed.symmetric.Ty, python categories, etc…
>
> what do you recommend for the seeded trace problem and golden ratio examples? if the current abstract structure cannot model seeded traces, which theoretical description does?

- [x] `python.additive` packs and unpacks tagged values with `pack_value` and `unpack_value`, `apply` unpacking `__call__`
- [x] `abc.CommutativeResiduatedMonoid` with a law that `over` and `under` coincide, used by `closed.symmetric.Ty`, `python.multiplicative.Ty` and the other symmetric closed types
- [ ] `fixed_point` leaves `python.function`, after daydream6728 rules on cycle detection
- [ ] changelog fragments and next-checks
- [WIP] @T-751f3d98-2026-12-09 15:58 a natural isomorphism between `X >> Y` and `Y << X` on `ClosedSymmetricCategory` replaces `abc.CommutativeResiduatedMonoid`, and `currying_symmetry` is restated through it
