`optyx.classical.PostselectBit()` on no bit raises a `ValueError` that
says to postselect on at least one bit or compose `Id()` instead, where
reading the first bit raised an `IndexError` ([next#314](https://github.com/rel-int/discopy-next/issues/314)).
