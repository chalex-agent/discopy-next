> let's run pylint only on merge and drop the rule for non-decreasing scores, replacing it with something less strict like no drop below 9
> ruff should be fast enough to run on every commit, anything else we can run to improve code quality?

- [x] CI runs pylint on a push to main only; ruff, flake8 and ty stay on every pull request
- [x] .pylintrc fail-under 9, CONTRIBUTING/AGENTS/next-checks drop the score that only rises
