"""Test library calls in complete Fixed deployments, including independent replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess
import sys

import fixed_views as views
from backend import lift

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/fixed/Schedule.lean"


def mixed(program):
    """Interleave local actions, ABI-narrow getters and shared arithmetic."""
    current, schedule = program.index("  view current()"), program.index("  external schedule(")
    freeze, end = program.index("  external freeze()"), program.rindex("\n}")
    header = program[:current].replace("  event Frozen", "  event Delayed(indexed uint256, uint256)\n  event Frozen")
    return (header + """  view manager() : address => s.owner
  external postpone(delay : uint256) => do
    require (msg.sender = s.owner ∧ 0 < delay)
    let endTime ← checked (s.deadline + delay)
    update s { deadline = endTime } emit Delayed(endTime, delay)

""" + program[freeze:end] + "\n\n" + program[current:schedule]
            + "  view endTime() : uint256 => s.deadline\n" + program[schedule:freeze] + "}\n")


def check_prices(report, expected):
    gas = report["gas"]
    assert "Hence.FixedGas.queries" in gas["basis"]["tables"]
    views = [m for m in gas["methods"] if m["view"]]
    assert {m["signature"] for m in views} == expected
    for m in views:
        assert m["status"] == "conditional" and m["body"] > 0
        assert m["frame"] == m["body"] + m["entryFee"]


def check_single(tmp):
    """A kernel view with no other methods still needs a checked price."""
    path = tmp / "Clock.lean"
    source = EXAMPLE.read_text().split("  external schedule(")[0] + "}\n"
    path.write_text(source.replace("contract Schedule", "contract Clock"))
    cli = [sys.executable, "-B", "scripts/hence_alpha.py"]
    args = [path, tmp / "clock", "--engine", "fixed", "--gas"]
    built = subprocess.check_output([*cli, "build", *args], cwd=ROOT)
    checked = subprocess.check_output([*cli, "verify", *args], cwd=ROOT)
    report = json.loads(built.splitlines()[-1])
    assert json.loads(checked.splitlines()[-1]) == report
    check_prices(report, {"current()"})


def check_mixed(tmp):
    path = tmp / EXAMPLE.name
    path.write_text(mixed(EXAMPLE.read_text()))
    cli = [sys.executable, "-B", "scripts/hence_alpha.py"]

    def package(name, exits, *forecast):
        out = tmp / name
        args = [path, out, "--engine", "fixed"]
        if name != "inline":
            args.append("--gas")
        built = subprocess.check_output([*cli, "build", *args, *forecast], cwd=ROOT)
        # Verification has only the approved source and package. In particular
        # it must recover both the dispatcher order and the word-return layout.
        checked = subprocess.check_output([*cli, "verify", *args], cwd=ROOT)
        if "--gas" in args:
            report = json.loads(built.splitlines()[-1])
            assert json.loads(checked.splitlines()[-1]) == report
            check_prices(report, {"manager()", "endTime()", "current()"})
            actions = {m["signature"]: m for m in report["gas"]["methods"] if not m["view"]}
            local = actions.pop("postpone(uint256)")
            assert local["status"] == "conditional" and local["body"] > 22100
            assert local["frame"] == local["entryFee"] + 105 + local["body"]
            assert actions.keys() == {"schedule(uint256,uint256)", "freeze()"}
            for action in actions.values():
                assert action["status"] == "conditional" and action["body"] > 4 * 22100
                assert action["frame"] == action["entryFee"] + 105 + action["body"]
            tables = report["gas"]["basis"]["tables"]
            assert sum(t.startswith("Hence.FixedGas.rampActions") for t in tables) == len(actions)
            if name == "combined":
                # Price proofs belong only to the temporary replay module.
                plain = tmp / "withoutGas"
                subprocess.check_output([*cli, "build", path, plain, "--engine", "fixed", *forecast], cwd=ROOT)
                assert {p.name: p.read_bytes() for p in out.iterdir()} == {
                    p.name: p.read_bytes() for p in plain.iterdir()}
        code = bytes.fromhex((out / "runtime.hex").read_text())
        assert code.count(lift.SIZED_RETURN) == exits, name
        assert "theorem total : Timed.Total" in (out / "Certificate.lean").read_text()
        return json.loads((out / "abi.json").read_text())

    shared = package("combined", 1, "--expected-calls", "200", "--call-weight", "manager=120")
    inline = package("inline", 2, "--call-weight", "endTime=10000")
    split = package("split", 1, "--call-weight", "current=5000")
    cert = (tmp / "split" / "Certificate.lean").read_text()
    assert "Ramp.runActive" in cert
    assert ".branch " in cert and ".swap 1" in cert and "then [4, 2] else [4, 3, 2, 1]" in cert
    assert shared == inline == split
    assert [r["name"] for r in shared if r["type"] == "function"] == [
        "manager", "postpone", "freeze", "current", "endTime", "schedule"]
    print("Mixed Schedule certified and replayed with shared and private getter exits")


def main(linked):
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        source, out = tmp / EXAMPLE.name, tmp / "image"
        program = EXAMPLE.read_text()
        source.write_text(program)
        weighted = dict(expected_calls=100, call_weights={"freeze":70})
        built = views.run("build", source, out, **weighted)
        assert views.run("verify", source, out) == built
        assert {row["name"] for row in json.loads(built["abi.json"]) if row["type"] == "function"} == {
            "current", "schedule", "freeze"}
        # The alias is a source-level binding. It must introduce no extra slots or instructions.
        inline = program.replace("  let price := ramp s.initial s.target s.started s.deadline msg.time\n", "")
        inline = inline.replace("← price", "← ramp s.initial s.target s.started s.deadline msg.time")
        assert inline != program and "← price" not in inline
        files = views.generate_package("build", source, out, None, inline, **weighted)
        for name in ("creation.hex", "runtime.hex", "abi.json"):
            assert files[name] == built[name], name
        for name in ("runtime.hex", "creation.hex"):
            f = out / name
            raw = built[name]
            f.write_text(("00" if raw[:2] != "00" else "01") + raw[2:])
            try:
                views.generate_package("verify", source, out, None, program)
            except ValueError as err:
                assert "unrecognized runtime" in str(err) or "differs from local compilation" in str(err)
            else:
                raise AssertionError("accepted different " + name)
            f.write_text(raw)
        if linked:
            # The local checked kernel may reorder guards with an empty
            # revert. An observable reason or a call must stop inference.
            import fixed_shared
            for guard in ('insist (msg.sender = s.owner) "sender"',
                          'let _ ← readWord s.owner "probe" []'):
                altered = program.replace("require (msg.sender = s.owner)", guard, 1)
                try:
                    fixed_shared.propose(views._prelude("Schedule", altered), "Schedule")
                except RuntimeError as err:
                    assert "expected an unconditional local result" in str(err), err
                else:
                    raise AssertionError(f"accepted nonlocal check {guard}")
            check_single(tmp)
            check_mixed(tmp)
            alt = tmp / "Auction.lean"
            alt.write_text(program.replace("contract Schedule ", "contract Auction ")
                           .replace("initial, target, started, deadline", "deadline, started, initial, target")
                           .replace("Scheduled(", "Updated(").replace("3600", "600")
                           .replace("freeze()", "stopNow()").replace("10000", "257")
                           .replace("schedule(rate : uint256, untilTime : uint256)",
                                    "offer(untilTime : uint256, rate : uint256)"))
            variant = views.run("build", alt, tmp / "second", call_weights={"current": 1200})
            assert ".binary .sub" in variant["Certificate.lean"]
            assert "Ramp.runActive" in variant["Certificate.lean"]
            assert variant["runtime.hex"] != built["runtime.hex"]
            assert '"Updated"' in variant["abi.json"]
            source.write_text(program.replace("s.started ≤ s.deadline", "s.started < s.deadline"))
            try:
                views.run("build", source, tmp / "invalid")
            except (SystemExit, RuntimeError) as exc:
                msg = str(exc)
                if not ("omega" in msg or "unsolved goals" in msg) or "timeout" in msg:
                    raise
            else:
                raise AssertionError("accepted an invariant false in the initial state")
            assert not (tmp / "invalid").exists()
        print("Fixed shared arithmetic, byte identity, weighted replay and negative controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--linked", action="store_true", help="also test mixed and renamed deployments")
    modes.add_argument("--mixed", action="store_true", help="only test the mixed Schedule profiles")
    args = parser.parse_args()
    if args.mixed:
        with TemporaryDirectory() as tmp:
            check_mixed(Path(tmp))
    else:
        main(args.linked)
