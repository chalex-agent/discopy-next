The `doctests` workflow fails a pull request that adds a public function,
class or method to `discopy/` with no doctest, unless it is labelled
`no-doctest`; `.github/scripts/doctest_coverage.py --report` prints the share
of each module's public names with one
([next#796](https://github.com/rel-int/discopy-next/pull/796)).
