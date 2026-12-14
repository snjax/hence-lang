"""Regression tests for automatic synthesis. No proof file is supplied by the test."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, parse, sample, trial
sys.path.insert(0, str(ROOT))
from backend.auto import compile_ast


def fail(raw, message):
    parsed = parse(raw)
    try:
        compile_ast(parsed)
    except ValueError as exc:
        if message in str(exc):
            return
        raise
    raise AssertionError("expected synthesis to decline")


def main():
    raw = sample("Distribution")
    fail(raw.replace(b"invariant earned == fees * 3", b""), "no independent affine equation")
    fail(raw.replace(b"fees * 3", b"fees * 5"), "fractional")
    edit = raw.replace(b"* 4", b"* 8").replace(b"* 3", b"* 7")
    edit = edit.replace(b"earned", b"share").replace(b"fees", b"charge")
    parsed = parse(edit)
    full = compile_ast(parsed, compact=False)
    direct = compile_ast(parsed, pinned={"share": 1})
    assert full.slots == {"units": 0, "share": 1, "charge": 2}
    assert direct.slots == {"units": 0, "share": 1}
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        compact = trial(folder / "edit", "Rebalanced output", edit)
        assert compact.slots == {"units": 0}
        assert len(compact.runtime) < len(full.runtime)
        assert compact.derived["share"] == ("mul", ("scalar", "units"), ("lit", 7))

        def wrong(image):
            # Mutate the relation between actual storage and the mathematical state.
            image.derived["share"] = "mul", ("scalar", "units"), ("lit", 6)
        trial(folder / "bad", "Inconsistent decoder", edit, fault=wrong, reject=True)


if __name__ == "__main__":
    main()
