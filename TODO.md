> toumix (12-04, in Amp thread T-34e6ecdf-3ecb-4d54-9c95-b580865793ee): "ha ok that clarifies everything: I misremembered the theorem being about optics in any symmetric category when it already needed the trace, so to_lens should only be defined if the base is symmetric traced and there's nothing special to do with the interaction module"

- [x] lens.to_int lands in interaction.Int(self.category), raising for a base that is not traced, citing Di Lavore and Román's note
- [WIP] @T-34e6ecdf-2026-12-04 09:42 doctest and test/lens.py over a traced base, changelog fragment
