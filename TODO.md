> cubic-dev-ai review 6175452846 on 44667081 (https://github.com/rel-int/discopy-next/pull/894#pullrequestreview-6175452846), and the failing `test (3.14)` of the same commit:
>
> > 1. discopy/messages.py:19 [P2] This new `NO_TRACE` message is overwritten by the existing `NO_TRACE` definition later in the module, so the two-argument trace error loses its intended codomain detail. Rename one constant and update its corresponding call sites.
> > 2. changelog.d/amp-feedback-terms.changed.md:2 [P2] Document the actual exception type here: this operation raises `AxiomError`, not a message.
> > 3. changelog.d/amp-feedback-terms.added.md:4 [P2] This wording overstates the scope of these rewrites: `tighten` and `strengthen` are only justified up to stream extensionality and memory order, rather than as equalities of free feedback diagrams.
> > 4. discopy/feedback/__init__.py:1456 [P2] `Constant.atoms()` crashes for structural boxes whose `time_step` is `None`, such as `Copy` and `Discard`.
> > 5. discopy/feedback/__init__.py:1296 [P3] This new guard makes the existing no-trace branch below unreachable, leaving duplicate error handling with two different format calls.
> > 6. changelog.d/amp-feedback-terms.changed.md:3 [P3] The `(#843)` suffix is not a linked changelog reference.
> > 7. discopy/monoidal.py:3915 [P3] This guard now accepts multi-output diagrams for tuple-enabled term factories, but `from_diagram` still documents only one output.
> >
> > CI: `discopy.dataflow.symmetric.Diagram.to_stream` and `test/dataflow/markov.py::test_an_undelayed_trace_has_no_stream` fail: "Trace(f) has no trace, only a delayed feedback" instead of "stream.Stream[markov.Diagram] has no trace".

- [WIP] @T-a455b24e-2026-12-03 17:59 Drop the trace guard and NO_TRACE message #894 duplicates from main's #843 fix (findings 1, 5, CI)
- [WIP] @T-a455b24e-2026-12-03 17:59 Constant.atoms of a box with no time step, e.g. Copy (finding 4)
- [WIP] @T-a455b24e-2026-12-03 17:59 Changelog: AxiomError, linked next#843 or dropped, rewrites qualified as stream-checked (findings 2, 3, 6)
- [WIP] @T-a455b24e-2026-12-03 17:59 from_diagram documents tuple outputs from feedback up (finding 7)
