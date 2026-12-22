"""Replay only inputs after deployment, then compare the machine with Cancun."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

import gas_meter
from service_requests import read_requests
from test_hence_replay import MARKET, SOURCE, hence

EXAMPLE = SOURCE / "Exchange.requests.json"


def inputs(history):
    for tx in history:
        assert tx["type"] == "CALL" and not tx.get("accessList")
        yield {"from": tx["from"], "to": tx["to"], "value": tx["value"], "input": tx["input"],
               "frameGas": tx["gasLimit"] - gas_meter.intrinsic(bytes.fromhex(tx["input"][2:])),
               "timestamp": tx["timestamp"], "gasPrice": tx["effectiveGasPrice"], "keep": True}


def children(rows):
    for row in rows:
        assert row["error"] in (None, "execution reverted")
        yield dict(kind=row["type"], value=row["value"], sender=row["from"], target=row["to"],
                   input=row["input"], status="returned" if row["error"] is None else "reverted",
                   output=row["output"])
        yield from children(row["children"])


def check(report, path):
    universal = report["replay"]["serviceNetwork"]["interleaved"]["universal"]
    assert universal["prefixes"] == dict(theorem="ServiceRoots.Prefixes", inputs="allFiniteLists",
                                         checked="ServiceRoots.inspect", stop="ServiceRoots.Blocked")
    selected = report["replay"]["selected"]
    assert selected["sha256"] == sha256(path.read_bytes()).hexdigest()
    assert selected["theorem"] == "Market.Replay.Book.Selected" and selected["start"] == "post-CREATE"
    assert not selected["conflictFallback"]
    facts = [row["claim"] for row in report["trust"]["additional"] if "Book.discover" in row["claim"]]
    assert any("Book.ready" in row and "Request.selected" in row for row in facts)
    assert any("Book.check" in row and "Request.selected" in row for row in facts)
    return selected["execution"]


def example(report, path=EXAMPLE):
    rows = check(report, path)
    summary = [x["summary"] for x in rows]
    assert [x["keep"] for x in summary] == [True, True, False, True, True]
    assert [x["status"] for x in summary] == ["returned"] * 4 + ["reverted"]
    assert [int(x["output"], 16) for x in summary[:4]] == [1, 81, 1, 81]
    assert [int(rows[i]["receipt"]["logs"][0]["data"], 16) for i in (0, 2)] == [81, 87]


def recorded(report, path, history, gas):
    rows = check(report, path)
    assert len(rows) == 168 and sum(x["summary"]["children"] for x in rows) == 190
    for tx, used, row in zip(history, gas, rows, strict=True):
        assert row["summary"] == dict(gasUsed=int(used["Market"]), keep=True,
            children=int(used["children"]), logs=len(tx["logs"]), output=tx["output"],
            status="returned" if tx["ok"] else "reverted")
        assert row["receipt"] == dict(logs=tx["logs"], children=list(children(tx["children"])))
    print("Matched 168 exact results and gas charges, all logs and 190 child calls")


def run(work, linked):
    assert len(read_requests(EXAMPLE)[0]) == 5
    path = work / "requests.json"
    row = json.loads(EXAMPLE.read_bytes())[0]
    for change in ({"children": []}, {"output": "0x"}, {"status": "returned"}, {"frameGas": -1},
                   {"value": 1}, {"keep": False, "gasPrice": 0}, {"from": "0x"}, {"timestamp": True}):
        path.write_text(json.dumps([row | change]))
        with TestCase().assertRaises(ValueError):
            read_requests(path)
    history = [json.loads(x) for x in (MARKET / "history.jsonl").read_text().splitlines()[5:]]
    gas = list(csv.DictReader((MARKET / "gas.tsv").read_text().splitlines(), delimiter="\t"))[5:]
    path.write_text(json.dumps(list(inputs(history))))
    assert len(read_requests(path)[0]) == 168
    if not linked:
        return
    args = (SOURCE, work / "package", "--engine", "market", "--trust", "native", "--replay", MARKET, "--requests")
    built = hence(work, "build", *args, EXAMPLE)
    example(built)
    verified = hence(work, "verify", *args, path, "--compare")
    recorded(verified, path, history, gas)
    assert built["sha256"] == verified["sha256"]
    assert built["replay"]["certificateSHA256"] != verified["replay"]["certificateSHA256"]
    for change, reason in (({"to": "0x" + "ab"*20}, "target outside deployment"),
                           ({"value": 10**40, "gasPrice": 1}, "invalid sender or insufficient funds")):
        path.write_text(json.dumps([row, row | change]))
        hence(work, "verify", *args, path, reject=f"Market request at index 1: {reason}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    with TemporaryDirectory() as tmp:
        run(Path(tmp), parser.parse_args().linked)
