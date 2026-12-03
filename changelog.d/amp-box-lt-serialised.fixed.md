`cat.Box.__lt__` compares the factory, then the `serialised_attrs` of a box
lexicographically, then its `repr`, so that of two unequal boxes exactly one
is less. Previously it compared names alone, which left two boxes with the
same name incomparable.
