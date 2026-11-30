`feedback.closed.symmetric.Eval` and `Coeval` print both their side and their delay, e.g.
`Eval(y >> x, left=False).d`: the evaluation dropped `left=False` and the coevaluation its
delay, so that `str_transparency` failed on an evaluation on the right.
