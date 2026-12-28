"""An invariant that does not mention the unknown of a method must follow from the conditions of the call.

    python3 -B scripts/test_core_kept.py

Each source of tests/core/small compiles without an open question about such an invariant. Without one of its
conditions the compiler has to refuse it, name the invariant and show a call that breaks it. See backend/core/kept.py.
The same holds for a field that outgrows its word although an invariant limits it: the invariant is the reason, not the word.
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

# A body, the line and the text of the invariant, and the calls that the error shows.
UNLIMITED = [
    ("state count: UInt\n  invariant count <= 100\n  external add(n: UInt) { count += n }", 3, "count <= 100", "add(101)", "count"),
    ("entity Member(who: address) { units: UInt }\n  invariant each m: Member, m.units <= 1000\n  external add(n: UInt) { Member(caller).units += n }",
     3, "Member.units[a] <= 1000", "add(1001)", "Member.units"),
    # Only the condition that limits the field is named, and not the other one of the same line.
    ("state count, most: UInt\n  invariant most <= 10^30 && count <= most\n  external raise(n: UInt) { require n <= 10^30 && n >= most most = n }\n"
     "  external add(n: UInt) { count += n }", 3, "count <= most", "add(3)", "count"),
    ("state count: UInt\n  invariant count <= 100\n  constructor(n: UInt) { count = n * n }", 3, "count <= 100", "constructor(50)", "count"),
    # The example is a call of the method itself, whatever its name is outside, and not of another one with the same name.
    ("state x, y, z: uint256\n  invariant z == x\n  invariant y <= 5\n  external f() { }\n  external f(n: uint256, m: uint256) { x = n y = m z = ? }\n"
     "  abi { f as state(uint256, uint256) }", 4, "y <= 5", None, "f(0, 6) succeeds and leaves y = 6"),
    # Nothing limits this field.
    ("state count, other: UInt\n  invariant other <= 100\n  external add(n: UInt) { count += n }", None, None, "add(2), then add(2^256-1)", "count"),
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
    # A reverted constructor cannot witness the violation. Check the last
    # input that reaches the write before the guard rejects larger inputs.
    _, error = lower((ROOT / "tests/core/small/FailsWhenMadeTooLow.hence").read_text())
    assert error and "invariant `a <= 3`" in error and "constructor(3)" in error, error
    # The low word is zero. Only the high word distinguishes these invariants.
    high = """contract High {
  state count: UInt
  invariant count == 2^256
  constructor(n: UInt) { require n == 2^128 count = n * n }
}"""
    assert lower(high)[1] is None
    _, error = lower(high.replace("== 2^256", "<= 100"))
    assert error and "constructor(2^128)" in error and "`count <= 100`" in error, error
    for body, line, rule, calls, field in UNLIMITED:
        _, error = lower(f"contract C {{\n  {body}\n}}\n")
        if calls is None:
            assert error and f"can break the invariant `{rule}`" in error and field in error and f"line {line}: " in error, error
            continue
        said = (f"a call can break the invariant `{rule}` in line {line}, for example {calls}. Write a `require` for it where {field} changes" if rule
                else f"{field} can need more than one word, for example after {calls}")
        assert error and error.partition(": ")[2] == said, f"expected: {said}\n     got: {error}"
    print(f"kept: {len(FAULTS)} sources without a condition and {len(UNLIMITED)} without a limit refused")


if __name__ == "__main__":
    main()
