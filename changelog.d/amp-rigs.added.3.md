`oplus`, written `|`, the sum of objects and arrows of a rig category, kept apart from the sum
`+` of parallel arrows: on `matrix.Matrix`, the direct sum its `@` computes, so that
`f + g == Matrix.copy(...) >> (f | g) >> Matrix.merge(...)`, and on `neural.network.Dims`.
`Matrix` is a `CMonCategory`, its sum checked by the property matrix.
