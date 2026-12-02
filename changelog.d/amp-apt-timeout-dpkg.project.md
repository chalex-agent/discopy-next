The setup action and the `paper` workflow put their apt timeout on the
download and no longer on dpkg: a slow mirror left the Graphviz install two
seconds, `timeout` killed it while dpkg configured, and the retry failed with
`dpkg was interrupted`
([next#852](https://github.com/rel-int/discopy-next/pull/852)).
