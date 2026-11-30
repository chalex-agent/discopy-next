> let's run pylint only on merge and drop the rule for non-decreasing scores, replacing it with something less strict like no drop below 9
> ruff should be fast enough to run on every commit, anything else we can run to improve code quality?

- [WIP] @T-e5f32d46-2026-11-30 08:40 CI runs pylint on a push to main only; ruff, flake8 and ty stay on every pull request
- [WIP] @T-e5f32d46-2026-11-30 08:40 .pylintrc fail-under 9, CONTRIBUTING/AGENTS/next-checks drop the score that only rises
