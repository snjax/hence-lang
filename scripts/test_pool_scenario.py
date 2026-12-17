"""Fresh constructors and actual requests. No archive or node supplies the answers."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from test_fem_replay import ROOT, THREE, fem
from verify_three_pool import scenario

EXAMPLE = ROOT / "examples/pools/ThreePool.requests.json"
FLAGS = ("--engine", "three-pool-linked", "--trust", "native", "--requests")


def validate(work):
    path = work / "input.json"
    original = json.loads(EXAMPLE.read_bytes())
    for section, key, value in (
        ("deployments", "gasLimit", True), ("deployments", "timestamp", -1),
        ("deployments", "role", "pool"), ("deployments", "role", "coin2"),
        ("deployments", "to", original["deployments"][1]["to"].upper().replace("X", "x")),
        ("deployments", "gasUsed", 0), ("deployments", "result", "0x"),
        ("deployments", "logs", []), ("requests", "output", "0x"),
        ("requests", "keep", 1), ("requests", "children", []),
    ):
        bad = deepcopy(original)
        bad[section][0][key] = value
        path.write_text(json.dumps(bad))
        try:
            scenario(None, path)
        except ValueError:
            continue
        raise AssertionError((section, key))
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
    assert calls[11]["output"].startswith("0x08c379a0") and calls[11]["logs"] == 0

    def amount(i):
        return int(calls[i]["output"], 16)

    assert amount(6) == 21 * 10**21
    assert amount(8) == amount(10) == amount(12)
    assert amount(5) == amount(7) == 999600
    assert amount(14) - amount(12) == 999599


def verify(work, package):
    check(fem(work, "verify", THREE, package, *FLAGS, EXAMPLE))
    path = work / "constructors.json"
    constructors(path)
    only = fem(work, "verify", THREE, package, *FLAGS, path)["scenario"]["journals"]["inputs"]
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
        fem(work, "verify", THREE, package, *FLAGS, path, reject="native_decide")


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
                check(fem(work, "build", THREE, package, *FLAGS, EXAMPLE))
            verify(work, package)
    print("Scenario checks passed")
