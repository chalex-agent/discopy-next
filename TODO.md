> middle ground sounds good let’s go

- [ ] Restore `hypothesis-example-db` replay on `fast` and make `--proptest-baseline` compare executed and statically omitted cells cleanly on PRs
- [ ] Run full cells for categories in modules touched by the PR diff under `fast` (`--proptest-changed` / `PROPTEST_CHANGED_MODULES` and `.github/workflows/proptest.yml`)
- [ ] Add unit and workflow tests, update `CONTRIBUTING.md`, add changelog fragment, and verify linters and collection
