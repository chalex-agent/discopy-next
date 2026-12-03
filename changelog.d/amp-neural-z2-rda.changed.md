`neural.network.Lens.copy` and `Lens.descent` sum with the new
`neural.network.add`, which is XOR on booleans: a copy of boolean tensors
sums its gradients in Z₂ rather than as integers, and a descent step at
rate `True` adds the gradient by XOR; on numbers nothing changes
([next#818](https://github.com/rel-int/discopy-next/pull/818)).
