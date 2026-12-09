"""
The differential test of the Lean model of diagrams against
:class:`discopy.monoidal.Diagram`: Hypothesis draws diagrams with one box per
layer and no colours, as a flat list of boxes and offsets that
:meth:`Diagram.decode` reads, the ``oracle``
binary composes, tensors and whiskers them, or applies a functor into
diagrams to them, in one run, and each answer is compared with the Python's.

The same is done for ``Monoidal.Diagram``, whose layers may hold several
boxes, written as :meth:`Diagram.encode` writes them: composition, tensor,
whiskering, :meth:`Diagram.to_staircases`, :meth:`Diagram.interchange`, the
steps of :meth:`Diagram.normalize` up to the first repeat,
:meth:`Diagram.normal_form` and :class:`InterchangeEquation`. Where Python
raises, the oracle answers ``null``. A box is named after its type, since
:meth:`Diagram.normal_form` detects a repeat by ``str``, where the Lean
compares diagrams.

It is skipped when the binary is not built. ``ORACLE_EXAMPLES`` is the number
of cases per seed, 2,000 by default, and ``ORACLE_SEEDS`` the seeds separated
by commas, ``0`` by default.
"""

import json
import os
import pathlib
import subprocess

import pytest
from hypothesis import HealthCheck, Phase, given, seed, settings
from hypothesis import strategies as st

from discopy.monoidal import Box, Diagram, Functor, InterchangeEquation, Ty
from discopy.utils import AxiomError

ORACLE = pathlib.Path(__file__).parent / ".lake" / "build" / "bin" / "oracle"
EXAMPLES = int(os.environ.get("ORACLE_EXAMPLES", "2000"))
SEEDS = tuple(map(int, os.environ.get("ORACLE_SEEDS", "0").split(",")))

types = st.lists(st.sampled_from("xyz"), max_size=3)


def drawn(strategy: st.SearchStrategy, random_seed: int) -> list:
    """ The cases Hypothesis generates from a strategy under a seed. """
    cases = []

    @seed(random_seed)
    @settings(max_examples=EXAMPLES, database=None, deadline=None,
              phases=(Phase.generate, ),
              suppress_health_check=(HealthCheck.too_slow, ))
    @given(strategy)
    def collect(case):
        cases.append(case)

    collect()  # pylint: disable=no-value-for-parameter
    return cases


def answers(cases: list[dict]) -> list[dict]:
    """ What the Lean model gives for each case, in one run. """
    if not ORACLE.exists():
        pytest.skip(f"{ORACLE} is not built: run `lake build` in discolean/")
    result = subprocess.run(
        [ORACLE], input="".join(json.dumps(case) + "\n" for case in cases),
        capture_output=True, text=True, check=True)
    return list(map(json.loads, result.stdout.splitlines()))


@st.composite
def diagrams(draw, dom: list[str]) -> dict:
    """ Up to four boxes, each on up to two wires of the codomain so far. """
    cod, boxes = dom, []
    for _ in range(draw(st.integers(0, 4))):
        offset = draw(st.integers(0, len(cod)))
        width = draw(st.integers(0, min(2, len(cod) - offset)))
        box = {"name": draw(st.sampled_from("fg")), "offset": offset,
               "dom": cod[offset:offset + width],
               "cod": draw(st.lists(st.sampled_from("xyz"), max_size=2))}
        cod = cod[:offset] + box["cod"] + cod[offset + width:]
        boxes.append(box)
    return {"dom": dom, "cod": cod, "boxes": boxes}


@st.composite
def cases(draw) -> dict:
    """ Two diagrams to compose or tensor, or one and a type to whisker. """
    op = draw(st.sampled_from(
        ["then", "tensor", "whisker_left", "whisker_right"]))
    f = draw(diagrams(draw(types)))
    if op == "then":
        return {"op": op, "f": f, "g": draw(diagrams(f["cod"]))}
    if op == "tensor":
        return {"op": op, "f": f, "g": draw(diagrams(draw(types)))}
    return {"op": op, "f": f, "ob": draw(types)}


@st.composite
def functors(draw) -> dict:
    """ A diagram and a functor into diagrams, by its wires and boxes. """
    ob = {wire: draw(st.lists(st.sampled_from("xyz"), max_size=2))
          for wire in "xyz"}
    f, ar = draw(diagrams(draw(types))), {}
    for box in f["boxes"]:
        key = (box["name"], tuple(box["dom"]), tuple(box["cod"]))
        if key in ar:
            continue
        dom, cod = (sum((ob[wire] for wire in box[side]), [])
                    for side in ("dom", "cod"))
        image = draw(diagrams(dom))
        if image["cod"] != cod:
            image["boxes"].append(
                {"name": "h", "offset": 0, "dom": image["cod"], "cod": cod})
            image["cod"] = cod
        ar[key] = {"name": box["name"], "dom": box["dom"], "cod": box["cod"],
                   "ar": image}
    return {"op": "functor", "f": f, "ar": list(ar.values()),
            "ob": [{"name": wire, "ob": image} for wire, image in ob.items()]}


def box_of(box: dict) -> Box:
    """ The box that a case names. """
    return Box(box["name"], Ty(*box["dom"]), Ty(*box["cod"]))


def decode(diagram: dict) -> Diagram:
    """ The diagram of the Python that a case or an answer encodes. """
    return Diagram.decode(Ty(*diagram["dom"]), [
        (box_of(box), box["offset"]) for box in diagram["boxes"]],
        cod=Ty(*diagram["cod"]))


def python(case: dict) -> Diagram:
    """ What the Python gives for a case. """
    f = decode(case["f"])
    if case["op"] == "functor":
        return Functor(
            ob_map={Ty(wire["name"]): Ty(*wire["ob"]) for wire in case["ob"]},
            ar_map={box_of(box): decode(box["ar"]) for box in case["ar"]})(f)
    return {
        "then": lambda: f >> decode(case["g"]),
        "tensor": lambda: f @ decode(case["g"]),
        "whisker_left": lambda: Ty(*case["ob"]) @ f,
        "whisker_right": lambda: f @ Ty(*case["ob"])}[case["op"]]()


@pytest.mark.parametrize("strategy", [cases, functors])
@pytest.mark.parametrize("random_seed", SEEDS)
def test_monoidal(random_seed, strategy):
    drawn_cases = drawn(strategy(), random_seed)
    results = answers(drawn_cases)
    assert len(results) == len(drawn_cases)
    for case, result in zip(drawn_cases, results):
        expected = python(case)
        assert decode(result) == expected, case
        assert [box["offset"] for box in result["boxes"]] == list(
            expected.offsets), case
    print(f"{strategy.__name__}: {len(drawn_cases)} agree under seed "
          f"{random_seed}, {len(set(map(json.dumps, drawn_cases)))} distinct")


@st.composite
def layered(draw, dom: list[str]) -> dict:
    """ Up to three layers of one or two boxes, four boxes in all. """
    cod, layers, count = dom, [], 0
    for _ in range(draw(st.integers(0, 3))):
        if count == 4:
            break
        boxes, new_cod, position, stop = [], [], 0, 0
        for _ in range(draw(st.integers(1, min(2, 4 - count)))):
            gap = draw(st.integers(0, len(cod) - position))
            start = position + gap
            width = draw(st.integers(0, min(2, len(cod) - start)))
            box_dom = cod[start:start + width]
            box_cod = draw(st.lists(st.sampled_from("xyz"), max_size=2))
            name = draw(st.sampled_from("fg"))
            boxes.append({
                "name": f"{name}_{''.join(box_dom)}_{''.join(box_cod)}",
                "dom": box_dom, "cod": box_cod, "offset": stop + gap})
            new_cod += cod[position:start] + box_cod
            position, stop = start + width, stop + gap + len(box_cod)
        cod, count = new_cod + cod[position:], count + len(boxes)
        layers.append(boxes)
    return {"dom": dom, "cod": cod, "layers": layers}


def decode_layers(diagram: dict) -> Diagram:
    """ The diagram of the Python that a layered case or answer encodes. """
    return Diagram.decode(Ty(*diagram["dom"]), [
        [(box_of(box), box["offset"]) for box in layer]
        for layer in diagram["layers"]], cod=Ty(*diagram["cod"]))


def encode_layers(diagram: Diagram) -> dict:
    """ A diagram of the Python as the oracle writes it. """
    def names(ty):
        return [str(wire) for wire in ty.inside]
    dom, layers = diagram.encode()
    return {"dom": names(dom), "cod": names(diagram.cod), "layers": [[{
        "name": box.name, "dom": names(box.dom), "cod": names(box.cod),
        "offset": offset} for box, offset in layer] for layer in layers]}


@st.composite
def layered_cases(draw) -> dict:
    """ An operation on diagrams with several boxes in a layer. """
    op = draw(st.sampled_from([
        "encode", "then", "tensor", "whisker_left", "whisker_right",
        "to_staircases", "interchange", "normalize", "normal_form",
        "equal"]))
    f = draw(layered(draw(types)))
    if op in ("interchange", "equal") and draw(st.booleans()):
        f = encode_layers(decode_layers(f).to_staircases())
    case = {"op": op, "f": f, "left": draw(st.booleans())}
    if op == "then":
        case["g"] = draw(layered(f["cod"]))
    if op == "tensor":
        case["g"] = draw(layered(draw(types)))
    if op in ("whisker_left", "whisker_right"):
        case["ob"] = draw(types)
    if op == "interchange":
        bound = len(f["layers"])
        case["i"], case["j"] = (draw(st.integers(0, bound)) for _ in "ij")
    if op == "equal":
        orbit = InterchangeEquation.orbit(decode_layers(f).to_staircases())
        case["g"] = encode_layers(draw(st.sampled_from(orbit)))\
            if draw(st.booleans()) else draw(layered(f["dom"]))
    return case


def layered_python(case: dict) -> dict | list | bool | None:
    """ What the Python gives for a layered case, as the oracle writes it. """
    f, left = decode_layers(case["f"]), case["left"]
    if case["op"] == "interchange":
        try:
            return encode_layers(f.interchange(case["i"], case["j"], left))
        except (IndexError, NotImplementedError, AxiomError):
            return None
    if case["op"] == "normalize":
        seen, steps = [f], []
        for step in f.normalize(left=left):
            steps.append(encode_layers(step))
            if step in seen:
                break
            seen.append(step)
        return steps
    if case["op"] == "normal_form":
        try:
            return encode_layers(f.normal_form())
        except NotImplementedError:
            return None
    if case["op"] == "equal":
        g = decode_layers(case["g"])
        return (f.dom, f.cod) == (g.dom, g.cod)\
            and bool(InterchangeEquation(f, g))
    return encode_layers({
        "encode": lambda: f,
        "then": lambda: f >> decode_layers(case["g"]),
        "tensor": lambda: f @ decode_layers(case["g"]),
        "whisker_left": lambda: Ty(*case["ob"]) @ f,
        "whisker_right": lambda: f @ Ty(*case["ob"]),
        "to_staircases": f.to_staircases}[case["op"]]())


@pytest.mark.parametrize("random_seed", SEEDS)
def test_layered(random_seed):
    drawn_cases = drawn(layered_cases(), random_seed)
    results = answers(drawn_cases)
    assert len(results) == len(drawn_cases)
    for case, result in zip(drawn_cases, results):
        assert result == layered_python(case), case
    ops = {case["op"] for case in drawn_cases}
    print(f"layered: {len(drawn_cases)} agree under seed {random_seed} "
          f"on {len(ops)} operations")
