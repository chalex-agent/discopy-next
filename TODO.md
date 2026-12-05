> Relayed by the discopy-lean Space (Amp thread T-01a242da-2ec9-75c8-b5f5-37f3a7e61042), in its words, not a quotation of toumix:
>
> toumix's ruling on posHalf_feedback: yes, keep it, and go further. Both half-delays are feedback functors. posHalf and negHalf must each preserve feedback, and this is a law of compact semicategories. Please add the negHalf law too, update free_exists/free_unique and the README to match, record the ruling on #973, and reply to the discopy-lean Space when done or blocked.

- [x] The delay of a feedback category preserves its feedback: `StrictFeedback.delay_feedback`, which the law below forces on the terms (decision to veto)
- [WIP] @T-7ee1c600-b1f1-421f-81b6-4dd90f98bb27-2026-12-05 09:02 `CompactSemicategory.negHalf_feedback`, both half-delays as feedback functors, and the terms satisfy it
- [ ] Statements, README and docstrings say so; changelog fragment
- [ ] Record the ruling on #973
