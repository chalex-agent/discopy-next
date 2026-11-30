CI runs pylint on `main` after a merge rather than on every pull request, and
`.pylintrc`'s `fail-under` is 9 rather than the score of `main`, which no
longer has to rise; flake8, ruff and ty still run on every pull request
([next#791](https://github.com/rel-int/discopy-next/pull/791)).
