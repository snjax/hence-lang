#!/usr/bin/env python3
"""Contracts of solc without a lock: whoever enters during a call finds the state that the source has there.

    test_core_unlocked.py [FILTER]      about ten seconds for each case

tests/unlocked/code has a small contract that pays out a token, versions of it that are wrong, call twice or give a reason if
the token fails, and one that sends ether on before it writes anything, each with the bytes of solc 0.8.36. tests/unlocked/specs
has the sources. A wrong pair has to be rejected at the call and for the expected reason."""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT/"tests/unlocked"
# What an open row has to say. MOST is the balance that no specification reaches.
MOST = 2**256 - 1
UNKNOWN = "no normal form of the specification was found here"
CASES = {
    # name: code, source, what one open row has to match, what none may match
    "right": ("till", "till", None, None),
    "two calls": ("twice", "twice", None, None),
    "writes after the call": ("late", "till", r's "owed" \[sender\] = s "owed" \[sender\] - amount', None),
    "does not say that others can come in": ("till", "silent", UNKNOWN, None),
    "leaves out a method": ("till", "partly", r"Exec\.Offered", None),
    "reads after an open call as if nobody had come in": ("twice", "twice-silent", UNKNOWN, None),
    # With little gas the code shows a wrong state, makes the same call, and then takes all gas as if it had been short.
    "shows a wrong state if gas is low": ("lower", "till", rf'{MOST} = s "owed" \[sender\] - amount', None),
    # The control for the case above: only INVALID is wrong here, not the state.
    "shows the right state if gas is low": ("lower-right", "till", "the code throws on this path", str(MOST)),
    # No write shows here that the frame is not static. A static call can only send on nothing.
    "sends ether before any write": ("pass", "pass", None, None),
    "sends another amount before any write": ("pass-free", "pass", "= amount", None),
    # A reason behind a call covers every way in which the call can fail.
    "gives a reason if the token fails": ("says", "says", None, None),
    "gives another reason than the source": ("says-wrong", "says", r'Abi\.message "no transfer"', None),
    "gives a reason of its own instead of that of the token": ("says", "its", r"Failure\.passed", None),
}


def run(code, source):
    """The report of this pair, with a bound for the gas that is large enough for all of them."""
    with tempfile.TemporaryDirectory() as d:
        work, package, spec = Path(d)/"work", Path(d)/"package", FOLDER/f"specs/{source}.hence"
        lift = [sys.executable, "-B", "-m", "backend.lift"]
        subprocess.run([*lift, "lift", FOLDER/f"code/{code}", "-o", work], cwd=ROOT, check=True, capture_output=True, text=True)
        method = "pass" if code.startswith("pass") else "take"
        (work/"link.json").write_text(json.dumps({"gas": {f"{method}(uint256)": 200000}}))
        subprocess.run([*lift, "link", work, spec, "-o", package], cwd=ROOT, check=True, capture_output=True, text=True)
        said = subprocess.run([sys.executable, "-B", ROOT/"scripts/core.py", "verify", spec, package, "--json", "--jobs", "1"],
                              cwd=ROOT, capture_output=True, text=True, timeout=300)
        try:
            return json.loads(said.stdout)
        except ValueError:
            raise RuntimeError(said.stderr[-600:]) from None


def wrong(report, wanted, never):
    """What is not as expected, or None."""
    if wanted is None:
        if report["status"] != "verified":
            return f"not verified: {report.get('open')}"
        return None if [x["contract"] for x in report.get("unlocked", [])] == ["Till"] else "the report does not say that there is no lock"
    if report["status"] != "rejected":
        return "verified"
    goals = [str(x["goal"]) for x in report["open"]]
    if not any(re.search(wanted, g) for g in goals):
        return f"rejected for another reason: {goals}"
    return f"also open: {never}" if never and any(never in g for g in goals) else None


def main():
    only, bad = "".join(sys.argv[1:2]), 0
    for name, (code, source, wanted, never) in CASES.items():
        if only in name:
            fault = wrong(run(code, source), wanted, never)
            bad += fault is not None
            print(f"{'FAULT' if fault else 'ok':5} {name}{': ' + fault[:700] if fault else ''}", flush=True)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
