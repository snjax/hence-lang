"""Check diagnostics for ambiguous, impossible and oversized transitions against the source bytes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import auto_ambiguity as probe
from verify_auto import ROOT, WORK, run


BRANCH = b"""contract Milestone {
  state cost: UInt
  invariant cost <= 1
  external deposit(a: UInt) {
    require 2 <= a
    if a <= 4 { cost = ? }
  }
}
"""

FUND = b"""contract Fund {
  state assets, issued: UInt
  invariant issued <= assets
  constructor() { assets = 1 issued = 1 }
  external reduce(n: UInt) { assets -= n issued -= n }
  external bounded(n: UInt) {
    require n <= 2^256 - 1 - assets
    assets += n
  }
  external bad(n: UInt) { issued += n }
  external deposit(n: UInt) {
    let k = max ? { k * assets <= n * issued }
    assets += n
    issued += k
  }
}
"""

BACKSTAGE = b"""contract Backstage {
  state unallocated, queued, paid, fees: UInt
  constructor() { unallocated = 120 }
  invariant unallocated + queued + paid + fees == 120
  external book(n: UInt) {
    require 0 < n
    require n <= unallocated
    unallocated -= n
    queued += n
  }
  external release(n: UInt) {
    require 0 < n
    require n <= queued
    queued -= n
    paid += n + 1
    fees = ?
  }
}
"""

COUNTER = b"""contract Counter {
  state total: UInt
  external bump(n: UInt) { total += n }
}
"""


def run_cli(path, method, expected, *out, issue='Ambiguous specification'):
    res = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", method, path, *out],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert res.returncode != 0 and issue in res.stdout, res.stdout
    assert expected in res.stdout and (method != "build" or "Compiler reported" in res.stdout), res.stdout
    assert all(not package.exists() for package in out)


def storage_width(folder, linked):
    last = 2**256 - 1
    # Underfunded debits, a headroom guard and a broken invariant all
    # exclude the earlier methods. Only the proportional deposit qualifies.
    case = probe.search(FUND, wide=[])
    assert case == dict(reached=True, prior=None, before=[["assets", 1], ["issued", 1]],
                        request=["deposit", [last]], field="assets", value=last + 1)
    message = probe.width_message(FUND, [], case)
    assert f"constructor() → deposit({last})" in message and "needs 257 bits" in message
    assert probe.width_message(FUND, ["assets", "issued"], case) is None

    # With only the deposit and no initial liquidity, every first call fails.
    unseeded = FUND[:FUND.index(b"  constructor")] + FUND[FUND.index(b"  external deposit"):]
    candidate = probe.search(unseeded, wide=[])
    assert candidate == dict(case, reached=False)
    assert "Reachability from the constructor is unconfirmed" in probe.width_message(unseeded, [], candidate)
    assert probe.width_message(unseeded, [], case) is None

    # The first sum fits. Only a second call requires an extra bit.
    for source, wide, bits, increment in [
            (COUNTER, [], 256, last),
            (COUNTER.replace(b"+= n", b"+= n * n"), ["total"], 512, last * last)]:
        row = probe.search(source, wide=wide)
        assert row["value"] == 2 * increment and row["prior"] == ["bump", [last]]
        msg = probe.width_message(source, wide, row)
        assert f"constructor() → bump({last}) → bump({last})" in msg
        assert f"needs {bits + 1} bits" in msg and f"provides {bits} bits" in msg
    assert probe.search(COUNTER.replace(b"total: UInt", b"total: uint256"), wide=[]) is None
    assert probe.search(COUNTER.replace(b"total +=", b"require n <= 2^256 - 1 - total total +="), wide=[]) is None
    with patch.object(probe, "search", side_effect=AssertionError("probed a successful build")):
        with probe.diagnosing(FUND, {}, folder):
            pass
    if linked:
        path = folder / "Counter.hence"
        path.write_bytes(COUNTER)
        run_cli(path, "build", f"constructor() → bump({last}) → bump({last})", folder / "oversized",
                issue="Storage width exceeded")
    print("Confirmed 256/512-bit overflow paths and distinguished an unconfirmed starting state")


def infeasible(folder, linked):
    run(ROOT, "build", "Hence.IR.Auto.Export")
    sources = ROOT / "examples/auto"
    original = sources / "affine/Sharing.hence"
    rows = [
        (original, [(b"    require count / 3 * 3 == count\n", b"")], "distribute(1)"),
        (sources / "Allocation.hence", [(b"reserved += amount", b"reserved += amount + 1")],
         "allocate(0, 0)"),
        (sources / "curves/ProductBand.hence",
         [(b"k = x * y", b"k = x * y + 1"), (b"y < k + x", b"y < k + 1")], "sell(0)"),
    ]
    paths = []
    for path, edits, _ in rows:
        raw = path.read_bytes()
        for old, new in edits:
            assert raw.count(old) == 1
            raw = raw.replace(old, new)
        dest = folder / ("broken-" + path.name)
        dest.write_bytes(raw)
        paths.append(dest)
    paths.append(sources / "Distribution.hence")
    def collect(script):
        output = run(ROOT, "env", "lean", "--run", "scripts/" + script, *map(str, paths))
        return [json.loads(row) for row in output.splitlines()]
    models = collect("Auto.lean")
    gaps = [row[1] for row in collect("FindAmbiguity.lean")]
    for path, parsed, gap, (_, _, witness) in zip(paths[:-1], models[:-1], gaps[:-1], rows, strict=True):
        message = probe.refute(path.read_bytes(), parsed, gap)
        assert message and witness in message, message
    # accrue(2) admits earned = 6 and fees = 2. Six lies outside the sample.
    assert gaps[-1] == ["accrue", [[2], [["units", 2]]]], gaps
    assert probe.refute(paths[-1].read_bytes(), models[-1], gaps[-1]) is None
    # Reintroduce the guard or change the arithmetic while preserving method names.
    assert probe.refute(original.read_bytes(), models[0], gaps[0]) is None
    relaxed = paths[0].read_bytes().replace(b"fee * 3 == received", b"fee <= received")
    assert probe.refute(relaxed, models[0], gaps[0]) is None
    if linked:
        run_cli(paths[0], "explain", rows[0][2], issue="Impossible transition")
        run_cli(paths[1], "build", rows[1][2], folder / "bad", issue="Impossible transition")
    print("Confirmed three impossible calls and rejected a missed solution and two stale witnesses")


def after_setup(folder, linked):
    path = folder / "Backstage.hence"
    path.write_bytes(BACKSTAGE)
    parsed = json.loads(run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", str(path)))
    pair, fixed, prior = probe.search(BACKSTAGE)
    assert pair is None and prior == ["book", [1]]
    trace = "constructor() → book(1) → release(1)"
    message = probe.refute(BACKSTAGE, parsed, fixed, prior)
    assert message and trace in message and "unallocated = 119, queued = 0, paid = 2" in message, message
    # Disabled setup, successful setup with different balances, or corrected payout.
    assert probe.refute(BACKSTAGE, parsed, fixed, ["book", [0]]) is None
    assert probe.refute(BACKSTAGE, parsed, fixed, ["book", [2]]) is None
    corrected = BACKSTAGE.replace(b"n + 1", b"n - (n / 5)")
    assert probe.refute(corrected, parsed, fixed, prior) is None
    assert probe.search(corrected) == [None, None, None]
    loose = BACKSTAGE.replace(b"n + 1", b"n - 1").replace(b"fees ==", b"fees <=")
    pair, gap, setup = probe.search(loose)
    assert gap is None and setup == prior
    message = probe.explain(loose, pair, setup)
    assert message and trace in message and "fees = 0 or fees = 1" in message, message
    assert probe.explain(loose, pair) is None
    if linked:
        run_cli(path, "explain", trace, issue="Impossible transition")
    print("Confirmed impossible and ambiguous payouts after setup and rejected stale witnesses")


def main(linked):
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", probe.MODULE)
    rows = [
        ("Allocation", b"fees == 10000", b"fees <= 10000", "fees = 0 or fees = 1"),
        ("curves/ProductBand", b"y < k + x", b"y <= k + x", "y = 5000000 or y = 5000001"),
        ("Distribution", b"invariant earned == fees * 3", b"", "earned = 0 or earned = 1"),
    ]
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        original, files = [], []
        for name, old, new, expected in rows:
            source = ROOT / "examples/auto" / (name + ".hence")
            loose = folder / source.name
            assert source.read_bytes().count(old) == 1
            loose.write_bytes(source.read_bytes().replace(old, new))
            original.append(source)
            files.append(loose)
        branch = folder / "Branch.hence"
        branch.write_bytes(BRANCH)
        files.append(branch)
        result = run(ROOT, "env", "lean", "--run", "scripts/FindAmbiguity.lean",
                     *map(str, original + files))
        candidates = [json.loads(line)[0] for line in result.splitlines()]
        assert candidates[:3] == [None] * 3
        cases = candidates[3:]
        for path, case, expected in zip(files, cases, [r[3] for r in rows] + ["deposit(2)"], strict=True):
            message = probe.explain(path.read_bytes(), case)
            assert message and expected in message, message
        # A plausible pair and a wrong precondition must both fail full replay.
        assert probe.explain(original[0].read_bytes(), cases[0]) is None
        cases[-1][1][0][0] = 1
        assert probe.explain(BRANCH, cases[-1]) is None
        with patch.object(probe, "search", side_effect=subprocess.TimeoutExpired("lean", 20)):
            failure = ValueError("unsupported equation")
            try:
                with probe.diagnosing(BRANCH, {}):
                    raise failure
            except ValueError as err:
                assert err is failure
            else:
                raise AssertionError("suppressed compiler failure")
        if linked:
            run_cli(files[0], "explain", "allocate(0, 1)")
            run_cli(files[1], "build", rows[1][3], folder / "package")
        infeasible(folder, linked)
        after_setup(folder, linked)
        storage_width(folder, linked)
    print("Confirmed four source ambiguities and rejected a stale source and a disabled branch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    main(parser.parse_args().linked)
