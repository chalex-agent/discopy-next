The constructors of object expressions in `discopy.testable` are rules: `Constructor`
subclasses `Rule`, and each constructor is the formation rule of the class of objects whose
structure it is. The objects of a category are the morphisms of a coloured monoid, whose `cut`
is the `Tensor` and whose `ax` the `Unit`; `abc.ColouredMonoid` adds `form_repeat`,
`ResiduatedMonoid` `form_over` and `form_under`, `Pregroup` `form_l` and `form_r`, and the new
`abc.DelayMonoid` and `abc.BangMonoid`, the objects of feedback and linear categories,
`form_delay` and `form_bang`. `Testable.constructors` lists them, so that objects are derived
from rules as morphisms are. `feedback.Ty` is a `DelayMonoid`, `linear.monoidal.Ty` a
`BangMonoid` and `closed.monoidal.Ty` a `ResiduatedMonoid`.
