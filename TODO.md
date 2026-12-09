> toumix read the GIF. Three changes:
>
> 1. Captions: add an attribute for frame captions to the GIF output (`Rewrite.to_gif` and wherever the frames are drawn), so the post's snippet does not hand-roll matplotlib and Pillow. Rule names should print cleanly, and a reversed Iterate should read as Deiterate.
>
> 2. The crucial one: we need a proper way to instantiate an axiom as a rewrite, and it goes well beyond peirce. Any law the library states, such as a constant being a function (`a >> copy == a @ a`), should be applicable as a rewrite step at an instance, rather than declared as a one-off step in a script. Some instances already have custom GIF animations, such as interchange and slide; the peirce rules need the same. Start from how interchange and slide do it. If the general design forks in a way toumix should pick, stop and reply here with the one question, your recommendation and the options, before building.
>
> 3. Change the example to the drinker's paradox: ∃x (D(x) → ∀y D(y)), derived from no premises as a black and white diagram, one captioned frame per rule, starting and ending with the formula. The snippet that makes it should be as short as the library now allows.
>
> toumix, answering whether a law applies only where it is stated (A) or anywhere unchecked (B):
>
> A
> for the drinker just add non-empty in the premise ie there exists x such that true

- [WIP] @T-38162d3d-2026-12-09 14:36 Law steps: Axiom.statement and Axiom.rewrite, a rewrite.Law step from one term of a stated law to another, named after it, with a default frame
- [WIP] @T-38162d3d-2026-12-09 14:51 Interchange and Slide as Law steps of bifunctoriality and braid_naturality, keeping their frames
- [WIP] @T-38162d3d-2026-12-09 14:36 Peirce's inferences as laws of alpha.Diagram checked by beta.Model, the Inference steps their instances; Extend a loose end into a cut, Iterate into the same area
- [ ] Move the NPR axioms from beta.Model to beta.Diagram, or file it
- [WIP] @T-38162d3d-2026-12-09 14:36 Captions: Rewrite.to_gif(captions=...) and drawing.to_gif, clean rule names, a reversed Iterate read as Deiterate
- [WIP] @T-38162d3d-2026-12-09 14:36 Drinker's paradox GIF from the premise ∃x ⊤, doctest and docs image
- [ ] Changelog fragment, design record, checks
