from pathlib import Path
import shutil
import subprocess

import pytest

from discopy import lean

ABC = Path(__file__).parents[1] / "discolean" / "DisCoLean" / "ABC.lean"


def test_abc_is_generated():
    "discolean/DisCoLean/ABC.lean is what `python -m discopy.lean` prints."
    assert ABC.read_text(encoding="utf-8") == lean.generate()


def test_hom_typing():
    "Rules bundle proofs; incompatible compositions do not typecheck."
    lake = shutil.which("lake")
    package = ABC.parents[1]
    built = package / ".lake/build/lib/lean/DisCoLean/ABC.olean"
    if lake is None or not built.exists():
        pytest.skip("Run `lake build` in discolean/ to check hom typing.")
    subprocess.run([lake, "env", "lean", "Typing.lean"],
                   cwd=package, check=True)
