A layer whose types are of its level already no longer casts each of them:
`Layer.level` says from the classes of its components, cached, which level
it reads its types at, and `Ty.tensor` tensors types of one class at once.
The tensor of diagrams had become 25 to 33% slower when every module got a
`Ty` of its own, and is 10 to 15% slower now
([next#832](https://github.com/rel-int/discopy-next/pull/832)).
