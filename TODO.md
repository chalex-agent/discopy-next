> In rel-int/discopy-next, fix issue #1000 (https://github.com/rel-int/discopy-next/issues/1000) on a new branch cut from `origin/main`. Do the work yourself in this thread; don't create another thread.
>
> The bug: on `main`, `python.multiplicative.Function.curry(0)` returns the function unchanged, while `exp(base, Ty())` is `Callable[[], tuple[...]]` rather than `base`. So currying the unit changes nothing on arrows but does change the codomain type, and `currying_eta_*`, `currying_naturality_*` and `currying_symmetry` fail on Python functions whenever the exponent is the unit:
>
> ```python
> from discopy.python import Function, Ty, exp
> f = Function(lambda x: x, bool, bool)
> assert f.curry(0).cod == Ty(bool) != exp(Ty(bool), Ty())
> ```
>
> The branch `amp/python-rig` (not merged, no PR yet) already fixes this inside its rewrite of `python`: there `exp(x, Ty())` returns `x`, and `ev(base, Ty())` is `id(base)`, with a regression test in `test/python/multiplicative.py` (`test_curry_and_trace_of_a_sum`). Use the same fix on `main`'s `python.multiplicative.exp` so the two branches agree and later merge without a fight. Keep the change small: `amp/python-rig` rewrites these files heavily.
>
> Follow AGENTS.md, RULES.md (a fresh `TODO.md` with this prompt quoted, claimed boxes, merges rather than rebases), STYLE.md and CONTRIBUTING.md: add a `changelog.d/` fragment under `fixed`, add one regression test, and run next-checks plus the property cells of `python.multiplicative` for the currying laws. The orb has one CPU, so never use `-n auto`. Never write the user's real name or email: sign commits as nightmare6728 <318672643+nightmare6728@users.noreply.github.com>, and refer to the user as daydream6728.
>
> When finished, use send_thread_message to send thread T-fa2f5638-2c19-4af2-b652-d250f928802b the branch, what changed, the evidence that the currying cells pass, and anything you could not do. Give the same result in your final answer.

- [WIP] @T-751f3d98-2026-12-08 17:07 `exp(base, Ty())` is `base` and `ev(base, Ty())` is `id(base)` in `python.multiplicative`, as on `amp/python-rig`
- [ ] one regression test in `test/python/multiplicative.py`
- [ ] `changelog.d/` fragment under `fixed`
- [ ] next-checks and the currying cells of `python.multiplicative` pass
