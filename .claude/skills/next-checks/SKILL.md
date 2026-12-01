---
name: next-checks
description: Run the gates of CONTRIBUTING.md's "Run the unit tests" on the current tree of rel-int/discopy-next (the full suite only with --full), one line per gate, ruff/ty/pylint diffed against the merge base. Use before every push and after merging main into a branch.
---

# next-checks

```bash
python3 -I .claude/skills/next-checks/checks.py [--only flake8,github,pylint,ruff,ty,tests,notebooks,changelog] [--full] [--all-notebooks] [--base REF]
```

Run from the root of the checkout or worktree under check; uncommitted and untracked files count.
Base is `merge-base(HEAD, origin/main)`; `git fetch origin main` first if it may be stale.

One line per gate, `PASS|FAIL|SKIP <gate>: <fact>`, then `base <sha>, <seconds>, logs <dir>`;
exit 1 on any FAIL. What the lines do not say:

- ruff and ty fail only on findings new since base, matched with line numbers ignored.
  pylint fails on a score below `fail-under` or any `fail-on` message (`.pylintrc`'s
  `unused-*` family) in head, even when base has it; its new messages are named, not failed on.
- pylint's score is the raw `json2` one, on a cached 3.14 venv synced like CI's lint job.
  `3.14 sync failed` means another interpreter: the score may differ from CI's by ~0.02.
  `FAIL lock` means `uv.lock` is stale, which CI rejects: run `uv lock`.
- `tests` runs each changed module's test file and doctests; it names modules with no test file.
  A nonzero pytest exit with no `FAILED` or `ERROR` line to diff is a FAIL; exit 5 (no test
  collected) is a SKIP.
  A change to `test/plugin.py`, `test/fixtures/` or a conftest only gets a collection check:
  run `--full` (~10 min locally, the whole suite under coverage, failures diffed with base).
- `changelog` SKIPs when no `changelog.d/` fragment was added or changed: add one if the
  change is user-facing, as CI's `changelog` workflow asks of any change to `discopy/`.
  It fails on a misnamed fragment or a conflict marker.
- SKIP is not PASS: say which gates skipped when you report.

pylint is left out by default, as CI runs it only on `main`; include it with `--only`, e.g.
`--only pylint`. Cost: it takes ~5 min,
serially, whenever `discopy/`, `.pylintrc`, `pyproject.toml` or
`uv.lock` changed since its last run (results are cached under `~/.cache/next-checks/` by
content). While iterating, use `--only flake8,ruff,ty,tests`; run the default gates once before pushing.

On FAIL the line names the first finding. For more, grep the log, never cat it:
`grep -n -m 20 '^FAILED\|^ERROR' <dir>/tests.log`, or grep `<dir>/pylint-head.json` for a
symbol (on a cache hit it holds the cached messages, one JSON list per line).

Local green is evidence for the checks that ran, not for CI: CI on the pushed branch, with `main`
merged in, remains the authority.
