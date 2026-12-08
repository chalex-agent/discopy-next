> do the dualrail fix on a stacked PR and simplify the implementation of #994 which seems to be special cased here.

- [x] Make the dual rail encoding one monoidal (or feedback) functor instance landing in the level of its diagram, each structural box giving its own image
- [x] Remove what only the dual rail needed: the classproperty codomains of #994, the DualRail factory and subclasses, Functor.composes
- [ ] Update the tests, docs and changelog
