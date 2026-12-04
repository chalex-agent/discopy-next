Terms of dataflow diagrams: `X.fix(lambda x: e)` defines a stream by its next value from its
values so far, `fby(first, rest)` is followed-by, and a constant has the `head` and `tail` of
its box, so that Fibonacci is `X.fix(lambda x: fby(zero, plus.d(fby(one.d, wait(x)), x)))`.
