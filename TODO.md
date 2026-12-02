> Feedback on the architecture diagram in the syntax section of the docs (drawn by docs/architecture.py, see also thread T-f1b236df-0311-4ba6-b767-baecae6803f2 "traced closed hierarchy, diagram first" for how it was built):
>
> - The unitality axiom for cat looks trivial. Make the three sides different drawings: the wire longer on the top and bottom for the LHS and RHS, so the identity being composed is visible.
> - Drop the linear, dataflow and feedback.closed columns: they take a lot of space and the diagrams are not very informative.
> - Remove the special drawing of discopy.closed.Curry with the trace: it's a nice trick but too confusing. Also remove Coeval from the boxes. All of that can be drawn again once discopy.interaction.Net is properly implemented.
>
> Regenerate the SVGs, build the docs locally and check the result visually with a screenshot. Do the work yourself, don't create another thread.

- [x] cat unitality: draw the identity as a longer wire on the left and right sides
- [x] drop the linear, dataflow and feedback.closed columns and their pictures
- [x] remove the curry-as-trace drawing of closed and feedback.closed, so no picture shows Coeval
- [x] regenerate the SVGs, build the docs and check a screenshot
- [ ] decide whether the Coeval class goes too (asked on the PR)
