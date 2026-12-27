#!/usr/bin/env python3
"""Contracts of solc and Vyper without a lock of ours: whoever enters during a call finds the state that the source has there.

    test_core_unlocked.py [FILTER]      about ten seconds for each case

tests/unlocked/code has a small contract that pays out a token, versions of it that are wrong, call twice or give a reason if
the token fails, their own or that of the token, one that sends ether on before it writes anything, and some with a lock in
their own storage. Most have the bytes of solc 0.8.36, and build.json names the compiler. tests/unlocked/specs has the sources.
A wrong pair has to be rejected at the call and for the expected reason."""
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
# The answer that they copy can have any length, so `take` has no gas bound.
ENDLESS = {"wrap", "its", "its-drops", "plain", "absent", "absent-other", "absent-not", "locked", "locked-hole", "locked-early", "bell", "stale"}
# The code fails without data after the debit and before the call. No commit fails there, so the source would have to.
GIVES_UP = r'"owed" \[sender\] < amount ∨'
UNKNOWN = "no normal form of the specification was found here"
# Nobody may be at the bell when the method begins, but somebody can be there after the transfer, so the path that gives up
# then must stay open. The statement asks for the world in which the frame gives up, see `Package.Acts.failed`.
OLD_LOOK = "it is not proved that this path is impossible"
# Somebody can have changed the total during the call.
CHANGED = r'^amount ≤ s\S* "total" \[\]$'
# Code that other tests use as well.
ELSEWHERE = {"wrap": ROOT/"tests/forms/Wrap/solc-0.8.26-legacy-200"}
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
    "shows the right state if gas is low": ("lower-right", "till", "it is not proved that this path is impossible", str(MOST)),
    # No write shows here that the frame is not static. A static call can only send on nothing.
    "sends ether before any write": ("pass", "pass", None, None),
    # Without a lock nothing can keep plain ether out during the call.
    "does not say that plain ether can come in": ("pass", "pass-partly", r"Exec\.Offered", None),
    "sends another amount before any write": ("pass-free", "pass", "= amount", None),
    # solc 0.8.26 with `unchecked { x += n; }`.
    "adds without a check": ("wrap", "wrap", None, None),
    "adds without a check, and the source has one": ("wrap", "wrap-checked", rf'% {MOST+1} =\s+s "total" \[\] \+ value$', None),
    # A reason behind a call covers every way in which the call can fail.
    "gives a reason if the token fails": ("says", "says", None, None),
    "gives another reason than the source": ("says-wrong", "says", r'Abi\.message "no transfer"', None),
    "gives a reason of its own instead of that of the token": ("says", "its", r"σ\.reply 5", None),
    "passes on the reason of the token": ("its", "its", None, None),
    "calls the token as solc writes it": ("plain", "its", None, None),
    # solc 0.8.4 looks for the code of the token before it calls it, and gives up without data if there is none.
    "looks whether the token is there": ("absent", "its", None, None),
    "gives up without the reason that the source has for this": ("absent", "says", GIVES_UP, None),
    "gives up because nobody is at another address": ("absent-other", "its", GIVES_UP, None),
    "gives up because the token is there": ("absent-not", "its", GIVES_UP, None),
    # The second call goes to a bell. The code looks for its code before the transfer, during which the bell can get code,
    # and gives up after it because of that old look. The specification would then ring the bell.
    "rings a bell after the transfer": ("bell", "bell", None, None),
    "gives up because of an old look at the bell": ("stale", "bell", OLD_LOOK, None),
    # These pay first and write a balance that they have read before. A lock in the storage keeps it true meanwhile.
    "has a lock in its storage": ("locked", "locked", None, None),
    "has a lock that one method does not ask for": ("locked-hole", "locked-hole", CHANGED, None),
    "opens its lock before the call": ("locked-early", "locked-early", CHANGED, None),
    "has a lock with a hole that its source does not have": ("locked-hole", "locked", "the code accepts the request on this path", None),
    # Between the first call and the last one the path never reads the reserve, and it is the same all the same.
    "has a lock around four calls": ("pair", "pair", None, None),
    "has a lock around four calls, and one method does not ask for it": ("pair-hole", "pair-hole", r"^EVM\.slice .* = \[\]$", None),
    "has the lock of Vyper": ("vyper", "vyper", None, None),
    "passes on a reason that its source replaces": ("its", "says", r'σ\.reply 5 = Abi\.message "no transfer"', None),
    "passes on a reason that its source does not name": ("its", "till", r"σ\.long 5 = 0", None),
    "keeps the reason of the token to itself": ("till", "its", r"σ\.long 5 = 0", None),
    # The executor does not follow this end. It must not take it for the whole reason.
    "leaves out the first byte of the reason": ("its-drops", "its", "symbolic return range", None),
}


def run(code, source):
    """The report of this pair, with a bound for the gas that is large enough for all of them."""
    with tempfile.TemporaryDirectory() as d:
        work, package, spec = Path(d)/"work", Path(d)/"package", FOLDER/f"specs/{source}.hence"
        lift = [sys.executable, "-B", "-m", "backend.lift"]
        subprocess.run([*lift, "lift", ELSEWHERE.get(code, FOLDER/f"code/{code}"), "-o", work], cwd=ROOT, check=True, capture_output=True, text=True)
        method = "pass" if code.startswith("pass") else "join" if code == "wrap" else "take"
        if not code.startswith(("pair", "vyper")):      # for these the link finds out itself that there is no bound
            (work/"link.json").write_text(json.dumps({"gas": {f"{method}(uint256)": None if code in ENDLESS else 200000}}))
        subprocess.run([*lift, "link", work, spec, "-o", package], cwd=ROOT, check=True, capture_output=True, text=True)
        said = subprocess.run([sys.executable, "-B", ROOT/"scripts/core.py", "verify", spec, package, "--json", "--jobs", "1"],
                              cwd=ROOT, capture_output=True, text=True, timeout=300)
        try:
            return json.loads(said.stdout)
        except ValueError:
            raise RuntimeError(said.stderr[-600:]) from None


def wrong(report, source, wanted, never):
    """What is not as expected, or None."""
    if wanted is None:
        if report["status"] != "verified":
            return f"not verified: {report.get('open')}"
        return None if [x["contract"] for x in report.get("unlocked", [])] == re.findall(r"^contract (\w+)", (FOLDER/f"specs/{source}.hence").read_text(), re.M) else "the report does not say that there is no lock"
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
            fault = wrong(run(code, source), source, wanted, never)
            bad += fault is not None
            print(f"{'FAULT' if fault else 'ok':5} {name}{': ' + fault[:700] if fault else ''}", flush=True)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
