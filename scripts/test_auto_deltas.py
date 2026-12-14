"""Check simultaneous credit/debit equations from DSL through creation and runtime."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from test_auto import WORK, trial, sample
sys.path.insert(0, str(WORK.parent))
from backend.auto import simultaneous


def replace_guard(img):
    # Use paid twice instead of checking that both debits can be covered.
    old, new = bytes.fromhex("600435"), bytes.fromhex("602435")
    assert img.runtime.count(old) == 1
    img.runtime = img.runtime.replace(old, new)


def main():
    raw = sample("Settlement")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        d = Path(tmp)
        one = trial(d/"net", "Refund after two debits", raw)
        other = trial(d/"permutation", "Reordered credit", raw.replace(
            b"reserve += recycled\n    reserve -= paid", b"reserve -= paid\n    reserve += recycled"))
        assert one.runtime == other.runtime
        trial(d/"incorrect", "Missing coverage of one debit", raw,
              fault=replace_guard, reject=True)
        trial(d/"equal", "Self movement", raw.replace(b"    reserve -= paid\n", b""))
        trial(d/"base", "Explicit base", raw.replace(
            b"reserve += recycled", b"reserve = paid").replace(b"    reserve -= paid\n", b""))
    for ops in [("unknown", "debit"), ("assign", "assign"), ("unknown", "assign")]:
        try:
            simultaneous([(op, "x", None if op == "unknown" else ("lit", 1)) for op in ops])
        except ValueError:
            continue
        raise AssertionError(ops)


if __name__ == "__main__":
    main()
