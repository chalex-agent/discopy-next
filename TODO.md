> cubic-dev-ai review 6130764202 on d938f3a7:
> 1. Statements/Rewriting.lean:101: the premise ignores `right.dom`; require `Diagram.Runs τ right hole.1 rs hole.2`.
> 2. Statements/Rewriting.lean:102: `rewrite_sound` never relates `kept` and `rs` to a host or the replaced image; add the host/image hypothesis of `match_sound`.
> 3. README.md:180: "the image is one of `match_sound`" is not grammatical.

- [WIP] @T-01a23155-2026-12-01 11:56 Pin the declared domain of the left and right sides with Diagram.Runs
- [WIP] @T-01a23155-2026-12-01 11:56 State rewrite_sound against the host: its map with the image replaced
- [WIP] @T-01a23155-2026-12-01 11:56 Reword the README bullet
