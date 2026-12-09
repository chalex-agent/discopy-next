> Fix rel-int/discopy-next#988 on a new branch from current `main` (`78fac75b`, with #990 and #783 merged): `channel.Diagram.Feedforward(f, mem=X).dagger()` raises `TypeError: Feedback.__init__() got an unexpected keyword argument 'left'`, because `frobenius.Feedforward.dagger` passes `left=self.left` and `optyx.channel.Feedback.__init__` takes no `left`. Following the ADR "A box's constructor takes its fields" (applied by #990), the optyx feedback should take the field a rebuild passes. Lift the `FEEDFORWARD_DAGGER` declaration of `generation` in `discopy/optyx/channel.py` and check that cell passes.

- [WIP] @T-be7067e3-2026-12-09 01:30 channel.Feedback takes left; a channel Feedforward leaves its delay unwritten, so its dagger is the feedback of its dagger
- [WIP] @T-be7067e3-2026-12-09 01:30 lift FEEDFORWARD_DAGGER and check optyx.channel.Diagram.generation passes
- [WIP] @T-be7067e3-2026-12-09 01:30 changelog fragment
