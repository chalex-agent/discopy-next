Variable names on wires: `Ob.named(name)` makes a wire carry the name of a variable as data,
ignored by equality, which `Diagram.name_wires` sets, the evaluation of a term puts on the wires
it binds and a drawing labels `x: X`, so that `Diagram.to_term` reads a wire back as its
variable; `X.fix(lambda x: e)` is the traced fixpoint of `x : X`, the guarded one becoming
`X.gfix`.
