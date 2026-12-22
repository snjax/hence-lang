"""Treat supplied proofs as data and reconstruct every property from the request."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from test_hence import ROOT, run


def exercise(base, linked):
    src = base / "Allocation.hence"
    raw = (ROOT / "examples/auto/Allocation.hence").read_bytes()
    src.write_bytes(raw)
    out = base / "Fees.lean"
    claim = "--nondecreasing", "fees"
    check = "--out", out, "--check"
    cmd = "prove", src
    exact = [*cmd, *claim, *check]
    run(base, *cmd, *claim, "--check", success=False, contains="--check requires --out")
    run(base, *exact, success=False, contains="expected a regular file")
    for opts in (("--relation", "local"), ("--engine", "fixed", *claim),
                 ("--engine", "fixed", "--conserves-supply"), ("--no-round-trip",)):
        run(base, *cmd, *opts, *check, success=False, contains="supports Auto")
    assert not out.exists()

    def snapshot(*paths):
        return [(p.read_bytes(), p.stat().st_mtime_ns) for p in paths]

    run(base, *cmd, *claim, "--out", out)
    saved = snapshot(out)
    run(base, *exact, contains="Verified existing property proof with strict replay")
    assert snapshot(out) == saved
    for opts in (("--constant", "fees"), ("--nonincreasing", "fees"), ("--nondecreasing", "fees + 0")):
        run(base, *cmd, *opts, *check, success=False, contains="proof differs")
    # Same ABI. Both versions satisfy this claim, with different economics.
    src.write_bytes(raw.replace(b"10000", b"9000"))
    assert src.read_bytes() != raw
    run(base, *exact, success=False, contains="proof differs")
    src.write_bytes(raw)
    alias = base / "Alias.lean"
    alias.symlink_to(out)
    run(base, *cmd, *claim, "--out", alias, "--check", success=False, contains="expected a regular file")
    marker = base / "marker"
    extra = f'\n#eval IO.FS.writeFile "{marker}" "executed"\n'.encode()
    out.write_bytes(saved[0][0] + extra)
    run(base, *exact, success=False, contains="proof differs")
    assert not marker.exists() and out.read_bytes() == saved[0][0] + extra
    out.write_bytes(saved[0][0])
    print("Read-only scalar replay rejected edits to source, query, direction and proof", flush=True)

    if linked:
        from test_auto_packing import stage
        bundle = stage(base, "implementation", raw, pins={})[0]
        run(base, *exact, "--package", bundle, contains="every finite run")
        auto = bundle / "AutoProof.lean"
        auto.write_bytes(auto.read_bytes() + extra)
        run(base, *exact, "--package", bundle, success=False, contains="proof differs")
        assert not marker.exists()
        print("Lifted saved property to a runtime and rejected supplied implementation proof code", flush=True)

    trust = base / "Native.lean"
    report = base / "Native.lean.trust.json"
    flags = *cmd, *claim, "--out", trust
    run(base, *flags, "--trust", "native")
    run(base, *flags, "--check", success=False, contains="unexpected trust report")
    receipt = json.loads(report.read_bytes())
    assert receipt["additional"]
    saved = snapshot(trust, report)
    run(base, *flags, "--check", "--trust", "native", contains="native replay")
    assert snapshot(trust, report) == saved
    receipt["additional"] = []
    report.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    run(base, *flags, "--check", "--trust", "native", success=False, contains="trust report differs")
    print("Matched native facts and rejected a stripped report with the correct proof digest", flush=True)

    # Distinct ratio fields keep their order even when the reciprocal is also invariant.
    src.write_bytes(b"contract Pair { state a, b: UInt external view left() = a }")
    pair = *cmd, "--nondecreasing-ratio"
    path = base / "Price.lean"
    flags = *pair, "a", "b", "--out", path
    run(base, *flags)
    run(base, *flags, "--check", contains="strict replay")
    run(base, *flags, "--check", "--trust", "native", success=False, contains="Price.lean.trust.json")
    run(base, *pair, "b", "a", "--out", path, "--check", success=False, contains="proof differs")
    print("Replayed the exact ratio and rejected its reciprocal", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), args.linked)
