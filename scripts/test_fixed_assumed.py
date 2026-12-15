"""Conditional Fixed invariants. Exercise both proof generation and rejection."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_assumed as check

BASE = check.fixed.ROOT / "examples/fixed"
SRC = BASE / "CountCache.lean"


def validate():
    parsed = check.parse("saved ≤ 5", ["count() <= 3", "balanceOf(address) <= 8"])
    assert parsed == ("saved", 5, {"count()": 3, "balanceOf(address)": 8})
    for bad in ("x", "x<=-1", "x <= 1.5", "x<=1<=2", "x<=0x10", "x<=0\ndef foo", "x<="+str(2**256)):
        try:
            check.parse(bad, [])
        except ValueError:
            continue
        raise AssertionError(f"invalid bound {bad!r}")
    assert check.parse("cached<=100", ["quote(uint256,address)<=50"])[2] == {"quote(uint256,address)": 50}
    for bad in ("count", "count(address,uint)", "count(,uint256)", "count() ≤ 0 ∨ True", 'c")bad('):
        try:
            check.parse("saved<=100", [bad+"<=10"])
        except ValueError:
            continue
        raise AssertionError(f"invalid getter {bad!r}")
    try:
        check.parse("saved<=100", ["count()<=1", "count()<=101"])
    except ValueError:
        return
    raise AssertionError("conflicting assumptions")


def run(folder, package=None):
    validate()
    mode = "native" if package else None
    out = folder / "Bound.lean"
    check.prove(SRC, "saved<=100", ["count()<=100"], out, package, trust=mode)
    meta = json.loads(out.with_suffix(".lean.assumptions.json").read_text())
    assert meta["sourceProofSHA256"] == hashlib.sha256(out.read_bytes()).hexdigest()
    assert meta["assumptions"] == [dict(signature="count()", target="any", arguments="any",
                                        reply="successful uint256", maximum=100)]
    assert meta["scope"] == ("supported-direct-histories" if package else "dsl")
    if package:
        assert "Timed.AssumedProperty" in out.read_text() and "Timed.TotalWithPeers" in out.read_text()
        report = json.loads(out.with_suffix(".lean.trust.json").read_text())
        assert report["sourceProofSHA256"] == meta["sourceProofSHA256"]
        assert {x["provider"] for x in report["additional"]} == {"native_decide"}
        return
    check.prove(BASE / "OracleCache.lean", "cached * 2 <= 200", ["balanceOf(address)<=100"])
    check.prove(BASE / "AllowanceCache.lean", "cached <= 100", ["allowance(address,address)<=100"])
    check.prove(SRC, "saved<="+str(2**256-1))
    other = folder / SRC.name
    other.write_text(SRC.read_text().replace("{counter := source}", "{counter := source, saved := 101}"))
    assert other.read_bytes() != SRC.read_bytes()
    for path, assumptions in ((SRC, []), (SRC, ["count()<=101"]), (SRC, ["count(address)<=100"]),
                              (SRC, ["other()<=100"]), (other, ["count()<=100"])):
        refused = folder / "Bad.lean"
        try:
            check.prove(path, "saved<=100", assumptions, refused)
        except SystemExit as exc:
            if "omega could not prove" not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted {path} with {assumptions}")
        assert not refused.exists() and not refused.with_suffix(".lean.assumptions.json").exists()
    print("Rejected missing, weak, mismatched and wrong-arity laws and an invalid initial state.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", type=Path, help="native CountCache package to include")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.package)
