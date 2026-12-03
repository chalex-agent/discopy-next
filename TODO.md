> Yes, remove the grammar alias, then start the SPINDLE port

- [x] lambek.abstract.spindle: the SPINDLE tagger, its ghosts and Parser.from_pretrained, a sentence read as a ProofNet as Tommaso's parse_with_ghosts does at word_samples=0
- [x] check it net for net against Tommaso's spindle/parser.py (wiki#200, c81a8dc) on a random small model
- [WIP] @T-d28ffdc4-2026-12-03 16:06 check it on rel-int/spindle-ccg-deberta-v3-large on WSJ 23 sentences, in an orb with more than 1 GB
- [WIP] @T-d28ffdc4-2026-12-03 16:06 temperature resampling of the words (word_samples > 0), which Tommaso's evaluation sweeps
- [WIP] @T-d28ffdc4-2026-12-03 16:06 move spindle to discopy.lambek.spindle and bobcat to discopy.lambek.bobcat, with imports, docs, tests and a changelog fragment for the move
