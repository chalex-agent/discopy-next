from pathlib import Path

from discopy import lean

ABC = Path(__file__).parents[1] / "discolean" / "DisCoLean" / "ABC.lean"


def test_abc_is_generated():
    "discolean/DisCoLean/ABC.lean is what `python -m discopy.lean` prints."
    assert ABC.read_text(encoding="utf-8") == lean.generate()


def test_monoid_composition_is_its_tensor():
    "The laws of a coloured monoid relate its ``comp`` to its ``tensor``."
    assert "cat.comp f g = cat.tensor f g" in lean.generate()
