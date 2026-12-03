> fix it by generating __lt__ from serialised_attrs in lexicographic order in a separate PR. lean does not need to replicate the serialised_attrs mechanism but should implement something equivalent

- [x] cat.Box.__lt__ compares the serialised_attrs lexicographically, then repr, so that of two unequal boxes exactly one is less
