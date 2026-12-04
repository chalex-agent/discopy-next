> All the screenshots in docs/notebooks/21-05-05-tallcat.md are broken (rendered at https://discopy-next.readthedocs.io/en/latest/notebooks/21-05-05-tallcat.html). There are about 50 of them, referenced as `![Screenshot...](attachment:Screenshot%202021-05-04%20at%2018.53.03.png)`. They were Jupyter cell attachments embedded in the original .ipynb, and the attachments were lost when the notebook was converted to marimo.
>
> First try to find them back: look in this repo's git history for the original docs/notebooks/21-05-05-tallcat.ipynb (and in upstream discopy/discopy on GitHub, any branch or old tag), and extract the base64 attachments from the cells' `attachments` field. If you recover them, wire them into the marimo notebook so they render on Read the Docs.
>
> Where an image cannot be recovered, guess what it showed from the surrounding text (braiding/hexagon equations, symmetry, Yang-Baxter, snake equations, compact closed lemmas, transpose, teleportation, copying/no-cloning, Frobenius laws, spider fusion, phases, bialgebra/Hopf laws, etc.) and redraw it with today's discopy (braided/symmetric/compact/frobenius modules, Equation drawings), replacing the screenshot with a code cell. The notebook predates discopy's support for drawing braids, so redrawing them is fine even where recovery works but the result is clearly better with code — use your judgement, and tell me which you did for each. The Selinger–Bian Clifford+T relations and the Vilmart ZX axioms slides (the 02.43 and 02.53 screenshots) are probably best recovered as images rather than redrawn.
>
> Check the docs build renders everything. Do the work yourself, don't create another thread. Reply to thread T-01a240ce-26f1-7057-bf82-df44284c08fb when finished with what was recovered vs redrawn.

- [WIP] @T-fe7fbdbe-2026-12-04 11:34 Recover the 48 attachments from the pre-marimo .ipynb into docs/_static/tallcat/
- [WIP] @T-fe7fbdbe-2026-12-04 11:35 Redraw the braid figures with discopy.braided, asserting the equations
- [ ] Check the docs build renders every image
