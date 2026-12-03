> toumix, live in https://ampcode.com/threads/T-cbc292e0-cdc6-4be9-b5e9-91af2d65dac6 on 2026-12-02:
>
> > Before filling in any gaps I want to align this implementation to the DisCoPy architecture: interaction nets should be a subclass of compact.Diagram with Agent as a subclass of Box with exactly one output, not a custom class (wtf is Symbol? way too generic of a name). It should come with a subclass of compact.Rewrite for the rules. I don't like Signature as a name, I think System is better. It should be a function which takes a pair of agents and returns the result of rewriting that pair.
> >
> > More mundane design decision: should we move this to the existing interaction module? so that interaction.Net is the subclass of compact.Diagram mentioned above?
>
> > circular import: not a good reason, move these to the interaction module so interaction depends on compact not the other way around
> > different construction: sure but Lafont's theorem shows that the rewrites fit in the Int construction of partial functions so it would make sense to have them both in the same module
> > any other objections I'm missing?
> >
> > compact.Rewrite should exist in an open PR already, your sibling thread is taking care of that https://ampcode.com/threads/T-a95462d5-8d09-4d33-859a-0d52a48dc026
> > we should not reinvent any new interface, only implement special methods for faster interaction net rewrites
> >
> > keep the typed nets, self-dual is super easy to implement as a special case but we want the general case
> > a frobenius interaction net is a misnomer, spiders break all the good properties of strong confluence
> >
> > let's state strong confluence as an axiom of interaction net rewrites
> >
> > let's also implement a term language for interaction nets, you know the one right?

- [x] Move the laws compact sets on interaction.Diagram[compact.Diagram] into interaction, so that interaction imports compact and compact no longer imports interaction
- [x] interaction.Agent(compact.Box): one output, the principal port, its auxiliary ports as domain, typed (a rule meets an output A with an output A.r through a cup)
- [x] interaction.Net(compact.Diagram): every box an Agent, no spiders
- [WIP] @T-99982528-a9b8-4795-8472-c077557e5549-2026-12-03 14:16 Interaction rules as compact rewrites: needs compact.Rewrite, i.e. #706 merged and extended to compact (rewrite.Rewrite[compact.Diagram]); a rule is a Step from an active pair to its right-hand side
- [x] interaction.System: a function from a pair of agents to their rule, or None; the symmetric interaction combinators as one, with labelled duplicators
- [x] Fast special methods on Net: active pairs and reduction on flat port lists, with the same results as the generic rewrites
- [WIP] @T-cbc292e0-2026-12-03 14:46 Strong confluence (the one-step diamond) as an Axiom of interaction net rewrites, checked by the property matrix
- [WIP] @T-01a23c3d-2026-12-03 14:10 The term language: the interaction calculus of Fernández and Mackie, terms, configurations and its four reduction rules, translated back and forth to Net
- [WIP] @T-01a23c3d-2026-12-03 14:11 The token machine as a functor into Int of partial functions, with Lafont's Prop. 5 (the path is invariant under reduction) as an Axiom
- [ ] Remove discopy.inet (Symbol, Signature, Rewriter): changelog fragments, an ADR in docs/adr/, docs/api
- [x] Update the Lafont listing of the paper (wiki claude/discopy-paper-564, section 10.3) to the new interface: rel-int/wiki#259, stacked on wiki#195, merges after this PR
