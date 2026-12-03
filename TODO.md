> Every functor class declares the abc its codomain must subclass, and the constructor raises when it does not (toumix, approving the inventory: "we already decided to move the stream primitives to a new subpackage discopy.dataflow, otherwise all your propostions make sense").
>
> toumix's rulings of 2026-12-03 on the five open cases, forwarded by Puck:
>
> > yeah ofc linear functors require LinearCategory, why not?
>
> > braided ofc
>
> > no it's not compact in general it's ribbon, but that's fine because ribbon is a subclass of rigid
>
> > yes everything declares its level
>
> > yes array is dagger
>
> > channel.Functor is one with channels as codomain right? yeah compact sounds right

- [ ] requires on cat.Functor, checked in its constructor, and on every functor class per the inventory of #771
- [ ] linear functors require LinearCategory; their codomains declare it
- [ ] dual rail is a braided.Functor; pregroup requires RigidCategory; quantum.channel.Functor requires CompactCategory
- [ ] every codomain the rule rejects declares its level, neural and test-only ones included, or the test uses a functor one level down
- [ ] call-time fallbacks (hasattr on the codomain) deleted
- [ ] changelog, ADR, every check of CONTRIBUTING.md
