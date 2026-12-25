"""An invariant that does not mention the unknown of a method must follow from the conditions of the call.

    python3 -B scripts/test_core_kept.py

Each source of tests/core/small compiles without an open question about such an invariant. Without one of its
conditions the compiler has to refuse it, name the invariant and show a call that breaks it. See backend/core/kept.py.
"""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
from backend.core import ir, stock
import core_solvers

# The source, a part of its text, what stands there instead, and the invariant that the error has to name.
FAULTS = [
    ("Join", " && dx <= cap - x", "", "x <= 1152921504606846975"),
    ("Join", " && m <= cap - s", "", "s <= 1152921504606846975"),
    ("LeastField", "require more <= 1000 - x", "require more <= 1000", "x <= 1000"),
    ("LimitOfPart", "require more <= 1000", "require more <= 1001", "Member.part[a] <= 1000"),
    ("FairLeave", "get * shares <= n * assets", "get <= assets", "nondecreasing(assets / shares)"),
    # With two coins the sum has no other entry that could hold the rest, so the example needs one in the coin itself.
    ("CoinsCleared", "require reserve[b] == 0", "", "sum(reserve) == held"),
    ("AboveTotal", "total += n", "total += 2 * n", "sum(Member.part) == total"),
]


def lower(text):
    """The notes of the compiler, or its error."""
    path = ROOT / ".work" / f"kept-{abs(hash(text))}.hence"
    path.write_text(text)
    try:
        run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", str(path)], cwd=ROOT, text=True, capture_output=True)
        return stock.lower(json.loads(run.stdout))[1], None
    except ir.IRError as exc:
        return None, str(exc)
    finally:
        path.unlink()


def one(fault):
    name, old, new, rule = fault
    text = (ROOT / f"tests/core/small/{name}.hence").read_text().partition("contract ")[2]
    text = f"contract {text}"
    assert text.count(old) == 1, f"{name} does not contain {old!r} once"
    notes, error = lower(text)
    assert error is None, f"{name} is refused: {error}"
    assert not any("is known to hold" in n for n in notes), f"{name}: {notes}"
    _, error = lower(text.replace(old, new))
    assert error, f"{name} compiles without its condition"
    assert f"can break the invariant `{rule}`" in error and "succeeds and leaves" in error, f"{name}: {error}"
    return f"{name}: {error.splitlines()[1]}"


def main():
    core_solvers.find()
    (ROOT / ".work").mkdir(exist_ok=True)
    for fault in FAULTS:
        print(one(fault), flush=True)
    print(f"kept: {len(FAULTS)} sources without a condition refused")


if __name__ == "__main__":
    main()
