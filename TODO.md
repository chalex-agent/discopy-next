> > makes me think we could add is_central attribute which says which boxes can be interchanged, true by default
>
> (@toumix, relayed by the Space thread T-01a1f4ee-c931-74fd-885d-63c60d406ca2 from T-bf71b00f-cf8e-4131-afbd-b46d88d23605, which found the closest literature to be Román–Sobociński, String Diagrams for Premonoidal Categories, arXiv:2305.06075, Thm 3.14: pure central generators plus effectful ones that do not interchange.)

- [x] Design agreed on the pull request: the defaults below stand unless USER rules otherwise
- [x] monoidal.Box.is_central, True by default: in ==, hash, repr (only when False), to_tree/from_tree (only when False), kept by dagger; plumbing is always central; Diagram.is_central is all(box.is_central for box in self.boxes), sound in any premonoidal category
- [x] interchange and monoidal.Interchange raise AxiomError when neither box is central (Power-Robinson: f ⋉ g = f ⋊ g as soon as one of them is central), so InterchangeEquation, Rewrite.foliation and the gifs follow
- [x] dependencies() chains the non-central boxes in order (the runtime wire of Román-Sobociński), so layerings, foliate, foliations and Layer.merge respect it
- [x] normal_form: the restricted Delpeuch-Vicary rewriting is not confluent (b, d non-central and a central on three wires: 'b d a' and 'a b d' are both irreducible); replace it by the greedy linear extension of dependencies() that takes the leftmost available box, equal to Delpeuch-Vicary's when every box is central
- [x] symmetric and up: foliation through the hypergraph and the hypergraph Equation forget the order of non-central boxes: fall back to merge_layers and raise in to_hypergraph until the runtime wire is threaded (follow-up)
- [x] CMap planar DPO (#829): keep only the matches whose interchanges_to witness exists
- [x] Functors: no check that a central box goes to a central arrow (a concrete codomain is monoidal, so every arrow is central), documented
- [x] Property matrix: boxes drawn with locations sometimes at the planar levels, hypergraph/map laws weakened to `locations=False`, and a `disjoint_interchange` law
- [x] Lean: Signature.central and the free effectful category, filed as an issue, filed as #884
- [x] changelog.d fragment, ADR, docs and doctests
