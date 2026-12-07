import DisCoLean.Cat.Arrow

namespace DisCoLean.Monoidal

/-- Generating wires and boxes of the singleton-region specialisation.
`Colouring` supplies lower boundaries without changing this alphabet. -/
structure Signature where
  Ob : Type
  Box : Type
  dom : Box → List Ob
  cod : Box → List Ob

end DisCoLean.Monoidal
