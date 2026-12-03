> 4. jump to fixing

- [ ] Fix `closed.monoidal.Functor.__call__` identity shortcut across codomains and term-vs-diagram dispatch when `other.constants` is empty (#837)
- [ ] Fix `closed.markov.Kappa` in `reduce()` / `BohmTree` and `normal_form()` on compound terms, and return `NotImplemented` in `closed.monoidal.TermBase.then` (#837)
- [ ] Cast `cod` via `self.functor.cod.ob.cast(cod)` in `closed.monoidal.Variable.__init__` (#911)
- [ ] Add changelog fragment, run tests and linters, delete `TODO.md`
