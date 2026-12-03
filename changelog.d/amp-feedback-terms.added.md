A term language for feedback categories: `S.feedback(lambda *xs, s: (*ys, t))` binds the
state `s : S.d` last and evaluates to a `Feedback`, terms side by side are a `Tuple`,
`wait(e)` and `f.d` are terms, `tighten`, `strengthen` and `slide` rewrite them by the axioms of
feedback, and `to_term` reads a feedback back as its binder.
