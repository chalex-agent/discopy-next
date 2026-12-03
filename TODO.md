> The marimo notebooks in the discopy-next docs (discopy-next.readthedocs.io) look ugly. Fix three things:
>
> 1. Embedded HTML is ugly: stop embedding marimo's static HTML export in an iframe. Render each notebook as a plain docs page instead, in the Sphinx theme like any other page: markdown cells as prose, code cells as highlighted code, outputs (text, DisCoPy's SVG drawings, images) inline below them. Pick the cleanest route (e.g. marimo export to ipynb/md with outputs, rendered by myst-nb or similar) and keep it fast enough for CI.
> 2. Get rid of the "Run or edit" stuff that tells readers to copy and paste command lines (marimo's static-export banner, and anything like it).
> 3. Remove the "This build does not run this notebook…" note that appears on every notebook page (the SKIPPED / DOWNLOADED templates in docs/export_notebooks.py). Pages should just show the notebook, no build-provenance note.
>
> Context: the current pipeline is docs/export_notebooks.py plus the `notebooks` job in .github/workflows/build.yml that publishes renders to the `rendered-notebooks` branch for Read the Docs to download (PR #765, thread https://ampcode.com/threads/T-dfc2c559-f01e-4088-ab6b-cc3bcebcdeb1). Keep RTD showing executed outputs without running notebooks there; adapt the published artifact to the new format if needed. Update test/export_notebooks.py and add a changelog.d fragment.
>
> Check the result in a browser on a few notebooks (light and dark theme) before reporting. Do the work yourself, no further threads. Reply to thread T-01a23ce6-05be-7301-92c1-019bbaa05edc when done, with before/after screenshots.

- [x] Export each notebook to .ipynb with its outputs and render it with myst-nb, no iframe
- [x] No marimo banner nor build-provenance note on any notebook page
- [x] Publish the executed .ipynb on rendered-notebooks for Read the Docs
- [x] Update test/export_notebooks.py and add a changelog.d fragment
- [x] Check a few notebooks in a browser, light and dark
