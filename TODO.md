> cubic-dev-ai, review of b1f75aad on https://github.com/rel-int/discopy-next/pull/854:
>
> > 1. discopy/interaction.py:2123: [P1] `Configuration.from_net` cannot convert nets containing rotated agents: the `is_dagger` branch leaves `z != 0` boxes unchanged, then `Term` rejects them. Handle rotations before constructing terms, or explicitly restrict and validate the accepted net representation instead of failing during conversion.
> >
> > 2. discopy/interaction.py:1701: [P1] `Rewriter` does not honor odd agent rotations: it uses `is_dagger` rather than `is_upside_down` when locating principals, selecting auxiliaries, and normalizing rule agents. Reductions involving valid rotated agents such as `gamma.r` can be missed or wired incorrectly; use `is_upside_down` consistently in these three methods.
> >
> > 3. discopy/interaction.py:1646: [P1] `Execution.agent` misclassifies odd rotations such as `gamma.r` because it checks `is_dagger` instead of `is_upside_down`. The token machine therefore sends tokens through the wrong port; use `box.is_upside_down` for both principal and auxiliary-side selection.

- [x] Configuration.from_net on rotated agents (thread 1)
- [x] Rewriter on rotated agents (thread 2)
- [WIP] @T-cbc292e0-2026-12-03 18:11 Execution.agent on rotated agents (thread 3)
