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


def test_dict_functor_into_drawing_draws_bubbles():
    from discopy.drawing import Drawing
    from discopy.monoidal import Box, Functor, Ty
    X = Ty("X")
    f = Box("f", X, X)
    F = Functor(ob_map={X: X.to_drawing()}, ar_map={f: f.to_drawing()},
                cod=Drawing)
    assert F(f.bubble()) == f.bubble().to_drawing()

