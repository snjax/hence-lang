"""Fresh constructors and actual requests. No archive or node supplies the answers."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from test_hence_replay import ROOT, THREE, hence
from verify_three_pool import scenario

EXAMPLE = ROOT / "examples/pools/ThreePool.requests.json"
FLAGS = ("--engine", "three-pool-linked", "--trust", "native", "--requests")


def validate(work):
    path = work / "input.json"
    original = json.loads(EXAMPLE.read_bytes())
    for section, key, value in (
        ("deployments", "gasLimit", True), ("deployments", "timestamp", -1),
        ("deployments", "gasPrice", True), ("deployments", "gasPrice", 2**256),
        ("deployments", "gasPrice", -1), ("deployments", "gasPrice", None),
        ("deployments", "role", "pool"), ("deployments", "role", "coin2"),
        ("deployments", "to", original["deployments"][1]["to"].upper().replace("X", "x")),
        ("deployments", "gasUsed", 0), ("deployments", "result", "0x"),
        ("deployments", "logs", []), ("requests", "output", "0x"),
        ("requests", "keep", 1), ("requests", "children", []),
        ("requests", "value", 1), ("requests", "accessList", []),
        ("requests", "gasPrice", True), ("requests", "gasPrice", 2**256),
    ):
        bad = deepcopy(original)
        bad[section][0][key] = value
        path.write_text(json.dumps(bad))
        try:
            scenario(None, path)
        except ValueError:
            continue
        raise AssertionError((section, key))
    account = original["requests"][0]["from"]
    for balances in ([account], {account: False}, {account: -1}, {account: 2**256},
                     {account: 1, account.upper().replace("X", "x"): 2},
                     {account: 2**256-1, original["requests"][0]["to"]: 1}):
        path.write_text(json.dumps(dict(original, balances=balances)))
        try:
            scenario(None, path)
        except ValueError:
            continue
        raise AssertionError(balances)
    for change in (dict(keep=False), dict(frameGas=2**64-1), dict(value=True),
                   dict(value=2**256), dict(value=-1), dict(accessList=[{}])):
        path.write_text(json.dumps(dict(original, requests=[dict(original["requests"][0], gasPrice=0, **change)])))
        try:
            scenario(None, path)
        except ValueError:
            continue
        raise AssertionError(change)
    history, inputs = scenario(None, EXAMPLE)
    assert history.workload.rows == 5 and len(inputs[0]) == 15
    assert history.workload.digest == inputs[1] == sha256(EXAMPLE.read_bytes()).hexdigest()
    assert inputs[2][9][1] == "0x3df02124"
    constructors(path)
    _, inputs = scenario(None, path)
    assert inputs[0] == inputs[2] == []


def constructors(path):
    data = json.loads(EXAMPLE.read_bytes())
    data["requests"] = []
    path.write_text(json.dumps(data))


def check(report):
    assert "replay" not in report
    result = report["scenario"]
    assert result["receipts"] == "computed" and result["deployments"] == 5
    assert result["certificateSHA256"] == report["trust"]["sourceProofSHA256"]
    audit = result["journals"]["inputs"]
    assert audit["localHistory"]["theorem"] == "JournalReplay.LocalHistory"
    assert audit["localHistory"]["domain"] == "JournalReplay.requestsExcept"
    assert audit["localHistory"]["excluded"] == dict(target="lp", selector="0xe1430e06", minBytes=68)
    assert audit["localHistory"]["keep"] == [True, False]
    assert audit["localHistory"]["methods"] == audit["lp"]["methods"]
    assert len(audit["localHistory"]["methods"]) == 13
    prefix = audit["prefixHistory"]
    assert prefix["theorem"] == "JournalReplay.PrefixHistory" and prefix["domain"] == "JournalReplay.direct"
    assert prefix["methods"] == audit["localHistory"]["methods"] + ["set_name"]
    assert prefix["keep"] == [True, False] and prefix["stop"] == "JournalReplay.Diagnosed"
    assert audit["lp"]["covered"] and audit["count"] == 15
    assert audit["selectedNetwork"]["theorem"] == "JournalReplay.SelectedNetwork"
    after = audit["afterSetup"]
    assert after["theorem"] == "JournalReplay.AfterSetup" and after["appliesToInputs"] is True
    assert after["domain"] == "JournalReplay.setupScope" and not audit["stableRole"]["confirmedInTrace"]
    execution = audit["execution"]
    assert len(execution["deployGas"]) == 5 and all(g > 0 for g in execution["deployGas"])
    calls = execution["calls"]
    assert len(calls) == 15 and all(q["gasUsed"] > 0 for q in calls)
    assert all(q["status"] == ("reverted" if i == 11 else "returned") for i, q in enumerate(calls))
    assert (calls[4]["children"], calls[4]["logs"]) == (7, 5)
    assert calls[9] == dict(calls[13], keep=False) and calls[13]["keep"]
    assert calls[9]["children"] == 2 and calls[9]["logs"] == 3
    receipts = execution["receipts"]
    assert receipts[9] == receipts[13] and len(receipts[9]["logs"]) == 3
    assert receipts[11]["logs"] == []
    assert len(receipts[4]["children"]) == 7 and len(receipts[4]["logs"]) == 5
    assert calls[11]["output"].startswith("0x08c379a0") and calls[11]["logs"] == 0

    def amount(i):
        return int(calls[i]["output"], 16)

    assert amount(6) == 21 * 10**21
    assert amount(8) == amount(10) == amount(12)
    assert amount(5) == amount(7) == 999600
    assert amount(14) - amount(12) == 999599


def paid(work, package):
    from gas_meter import intrinsic
    path = work / "priced.json"
    data = json.loads(EXAMPLE.read_bytes())
    rows = data["requests"]
    account = rows[0]["from"]
    amounts = {account: 10**18, rows[1]["to"]: 73}
    data["balances"] = amounts
    priced = [dict(r, gasPrice=2) if r["keep"] else r for r in rows]
    priced += [dict(rows[i], gasPrice=3, value=123) for i in [0, 1, 4]]
    priced += [dict(rows[0], input="0xe1430e06", gasPrice=2, value=1),
               dict(rows[6], gasPrice=2, value=9, frameGas=0)]
    warm = dict(address=rows[6]["to"], storageKeys=["0x" + "00"*32])
    priced += [dict(rows[6], gasPrice=3, accessList=[warm]),
               dict(rows[6], gasPrice=3, accessList=[warm, warm])]
    data["requests"] = priced
    path.write_text(json.dumps(data))
    args = ("verify", THREE, package, *FLAGS, path)
    inputs = hence(work, *args)["scenario"]["journals"]["inputs"]
    assert inputs["balances"]["theorem"] == "JournalReplay.Balanced"
    assert inputs["afterSetup"]["appliesToInputs"] and inputs["lp"]["malformed"] == 3
    execution = inputs["execution"]
    charges, calls = execution["funding"], execution["calls"]
    assert all(c["status"] == "reverted" and not c["children"] and not c["logs"] for c in calls[15:19])
    assert calls[19]["status"] == "exception" and calls[19]["gasUsed"] == intrinsic(bytes.fromhex(rows[6]["input"][2:]))
    assert calls[21]["gasUsed"] == calls[20]["gasUsed"] + 4300
    assert calls[21]["output"] == calls[20]["output"] == calls[6]["output"]
    spent = sum(q.get("gasPrice", 0) * o["gasUsed"] for q, o in zip(priced, calls, strict=True))
    assert charges["initial"] == amounts and charges["final"] == amounts | {account: amounts[account] - spent}

    # Total upfront funds must be available even for an immediate revert.
    # Both calls are individually affordable. The first debit leaves the second one wei short.
    first = priced[0]
    second = priced[15]
    available = first["gasPrice"] * calls[0]["gasUsed"] + second["value"] - 1 + second["gasPrice"] * (
        second["frameGas"] + intrinsic(bytes.fromhex(second["input"][2:])))
    data.update(requests=[first, second], balances={account: available})
    path.write_text(json.dumps(data))
    hence(work, *args, reject="Unpayable request index 1 (zero-based)")


def verify(work, package):
    check(hence(work, "verify", THREE, package, *FLAGS, EXAMPLE))
    paid(work, package)
    data = json.loads(EXAMPLE.read_bytes())
    data["requests"] = [dict(data["requests"][0], gasPrice=0, **{"from": "0x" + "00"*19 + "0a"})]
    invalid = work / "invalid.json"
    invalid.write_text(json.dumps(data))
    hence(work, "verify", THREE, package, *FLAGS, invalid, reject="Invalid request envelope index 0 (zero-based)")
    path = work / "constructors.json"
    constructors(path)
    start = hence(work, "verify", THREE, package, *FLAGS, path)["scenario"]
    launch = start["activation"]["launch"]
    assert launch["theorem"] == "ThreePool.Launch.Supports"
    assert launch["historyWitness"] == "empty"
    assert launch["policies"] == ["handoff", "decoded"]
    only = start["journals"]["inputs"]
    assert only["execution"]["receipts"] == []
    assert only["execution"]["calls"] == [] and only["count"] == 0
    assert only["afterSetup"]["appliesToInputs"] is False
    assert only["selectedNetwork"]["requiresSetup"] is False
    assert only["localHistory"]["theorem"] == "JournalReplay.LocalHistory"
    assert only["prefixHistory"]["theorem"] == "JournalReplay.PrefixHistory"
    # All of these are well-typed inputs. The delivery theorem must reject them.
    path = work / "bad.json"
    for mutation in ("gas", "roles", "sender"):
        data = json.loads(EXAMPLE.read_bytes())
        rows = data["deployments"]
        if mutation == "gas":
            rows[1]["gasLimit"] = 0
        elif mutation == "roles":
            rows[0]["role"], rows[1]["role"] = rows[1]["role"], rows[0]["role"]
        else:
            rows[0]["from"] = rows[4]["to"]
        path.write_text(json.dumps(data))
        scenario(None, path)
        hence(work, "verify", THREE, package, *FLAGS, path, reject="native_decide")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--package", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        validate(work)
        if args.linked or args.package is not None:
            package = args.package.resolve() if args.package else work / "pool"
            if args.package is None:
                check(hence(work, "build", THREE, package, *FLAGS, EXAMPLE))
            verify(work, package)
            if args.linked and os.environ.get("FIXED_ANVIL") == "1":
                import subprocess
                import sys
                subprocess.run([sys.executable, "-B", str(ROOT / "scripts/test_pool_paid_anvil.py"),
                                "--package", str(package)], check=True)
    print("Scenario checks passed")
