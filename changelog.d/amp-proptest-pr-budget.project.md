A pull request's `proptest` job draws `pr`'s twenty examples per cell under
`fast` rather than a hundred, and times out after 45 minutes like `main`'s, so
a pull request touching many modules no longer times out
([next#998](https://github.com/rel-int/discopy-next/pull/998)).
