from discopy.drawing import spiral


def test_foliation_of_planar_matches():
    """ Folding the interchangers that reach a planar match keeps its steps
    and its boundary, each layer composes with the next, and it is shorter:
    steps that rewrite other layers happen at once. """
    lengths = {2: [(16, 12)], 3: [(43, 26), (28, 20), (51, 31)]}
    for n_cups, expected in lengths.items():
        diagram = spiral(n_cups)
        cap = diagram.boxes[1]
        found = []
        for match in diagram.to_map().match((cap @ cap).to_map()):
            rewrite = diagram.interchanges_to(match.substitute(cap @ cap))
            folded = rewrite.foliation()
            assert (folded.dom, folded.cod) == (rewrite.dom, rewrite.cod)
            assert all(layer.cod == then.dom for layer, then
                       in zip(folded.inside, folded.inside[1:]))
            assert sorted(map(str, (
                step for layer in folded.inside for step in layer.steps)))\
                == sorted(map(str, (
                    step for layer in rewrite.inside for step in layer.steps)))
            found.append((len(rewrite.inside), len(folded.inside)))
        assert found == expected


def test_reidemeister_3_and_whiskered_compact_rewrite_to():
    """ Braided Slide (Reidemeister III) and whiskered compact steps are
    recognised by Diagram.rewrite_to and produce valid tweened frames. """
    from discopy import braided, compact
    x, y, z = map(braided.Ty, "xyz")
    r3 = x @ braided.Braid(y, z) >> braided.Braid(x, z) @ y\
        >> z @ braided.Braid(x, y)
    r3_cod = braided.Braid(x, y) @ z >> y @ braided.Braid(x, z)\
        >> braided.Braid(y, z) @ x
    step = r3.rewrite_to(r3_cod)
    assert step.cod == r3_cod
    assert isinstance(step.inside[0].steps[0], braided.Slide)

    cx, cy, cz = map(compact.Ty, "xyz")
    swaps = cz @ compact.Swap(cx, cy) >> cz @ compact.Swap(cy, cx)
    unbraid = swaps.rewrite_to(compact.Id(cz @ cx @ cy))
    assert unbraid == braided.Unbraid(cx, cy).whisker(left=cz)
    frames = unbraid.frames(tween=4)
    assert frames[0] == swaps.to_drawing()
    assert frames[-1] == compact.Id(cz @ cx @ cy).to_drawing()
