`cat.Box.__lt__` compares the factory, then the `serialised_attrs` of a box
lexicographically, then its `repr`, so that of two unequal boxes exactly one
is less, where it compared names alone and two boxes of one name were
incomparable.
