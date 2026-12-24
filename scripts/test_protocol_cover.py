"""Check pool coverage against the Cancun call trees and generate input-only journals.

--write DIR keeps the request arrays. --linked also builds and verifies both
packages, checking fresh journals separately from the recorded --replay.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from gas_meter import intrinsic
from service_requests import read_requests
from test_hence_replay import MARKET, POOL, ROOT, SOURCE, THREE, hence

NAME, SUPPLY, SETUP, QUOTE = "0x06fdde03", "0x18160ddd", "0x66d38203", "0x59e94862"
PRICE, DY = "0xbb7b8b80", "0x5e0d443f"


def observed(rows, targets):
    """Only retained paths. Stop at *each* failed ancestor before descending."""
    found = {a: {"direct": set(), "nested": set()} for a in targets}

    def visit(frame, kind):
        if frame["error"] is not None or not frame.get("keep", True):
            return
        addr, data = frame["to"], frame["input"]
        if addr in found:
            if data == "0x" and frame["value"] > 0:
                found[addr][kind].add("receive")
            elif len(data) >= 10:
                found[addr][kind].add(data[:10])
        for child in frame.get("children", []):
            visit(child, "nested")

    for row in rows:
        visit(row, "direct")
    return found


def entries(found):
    return set().union(*(s for t in found.values() for s in t.values()))


def requests(rows):
    for t in rows:
        assert t["type"] == "CALL" and not t.get("accessList")
        x = {k: t[k] for k in ("from", "to", "timestamp", "input")}
        x["frameGas"] = t["gasLimit"] - intrinsic(bytes.fromhex(t["input"][2:]))
        x["keep"] = t.get("keep", True)
        if x["keep"] and "effectiveGasPrice" in t:
            x.update(value=t["value"], gasPrice=t["effectiveGasPrice"])
        else:
            assert not t["value"]
        yield x


def market(rows, addresses):
    a, b = addresses["poolA"], addresses["poolB"]
    seen = observed(rows, [a, b])
    assert (len(seen[a]["direct"]), seen[a]["nested"]) == (34, {SETUP})
    assert (len(seen[b]["direct"]), seen[b]["nested"]) == (
        8, {SETUP, QUOTE, "0xad65d76d", "0x0b573638"})
    assert len(entries(seen)) == 35 and "receive" in seen[a]["direct"]
    empty = [t for t in rows if t["input"] == "0x"]
    assert [(t["to"], t["value"], t["ok"], t["output"]) for t in empty] == [
        (a, 0, False, "0x"), (a, 10**15, True, "0x")]
    # Successful name() remains only on B. An accidental fallback to the
    # recorded trace would still report this direct selector on A.
    fresh = [t | {"keep": False} if t["to"] == a and t["input"] == NAME else t for t in rows]
    assert NAME not in observed(fresh, [a])[a]["direct"]
    yield "fresh", fresh, set()
    # An ERC20 token implements the same selector as the pool's LP receipt.
    yield "peer", [t | {"to": addresses["tokenA"]} if t["input"] == SUPPLY else t for t in rows], {SUPPLY}
    # Preserve the paid trade via ethToTokenSwapInput(1, now). The zero-value
    # empty call still reverts and ETH payments to ordinary accounts still occur.
    named = f"0xf39b5b9b{1:064x}{empty[1]['timestamp']:064x}"
    yield "unreceived", [t | {"input": named} if t is empty[1] else t for t in rows], {"receive"}
    # Keep tx 142, whose STATICCALL to B succeeds before A reverts. Discard
    # direct successful quotes and all subsequent routes using that quote.
    routed = {"0xb040d545", "0xf3c0efe9", "0xea650c7d", "0x981a1327"}
    rolled = [t | {"keep": False} if t["input"][:10] == QUOTE or
              (t["index"] > 142 and t["input"][:10] in routed) else t for t in rows]
    parent, = (t for t in rolled if t["index"] == 142)
    assert not parent["ok"] and any(c["to"] == b and c["type"] == "STATICCALL" and
        c["input"][:10] == QUOTE and c["error"] is None for c in parent["children"])
    yield "rollback", rolled, routed | {QUOTE}


def three_pool(rows, addresses):
    seen = observed(rows, [addresses["pool"]])
    assert len(entries(seen)) == 38 and not seen[addresses["pool"]]["nested"]
    # The first of two successful get_dy calls is enough.
    fresh = [t | {"keep": False} if t["index"] == 16 else t for t in rows]
    yield "fresh", fresh, set()
    yield "discard", [t | {"keep": False} if t["input"] == PRICE else t for t in rows], {PRICE}
    # Keep both genuine reverts, no successful get_dy in the input list.
    yield "reverted", [t for t in rows if t["input"][:10] != DY or not t["ok"]], {DY}


def check(report, expected, engine, source):
    cover = report["coverage"]
    assert cover["settlement"] == dict(
        theorem="ServiceRoots.Checks.Projected.atomic",
        scope="admitted call journal after deployment and registration",
        failedFrames="Rollback.OnFailure", failedRequests="Request.Uncommitted",
        senderDebit="(gasLimit - gasLeft) * effectiveGasPrice", frameOnlyDebit=0)
    if engine == "market":
        assert cover["inputAudit"] == dict(
            theorem="Market.Replay.Book.InputAudit", source=source,
            participants="Market.Replay.Book.fromInputs", check="Market.Replay.Next.checkCovered")
    elif engine == "market-factory":
        assert cover["inputAudit"] == dict(
            theorem="Market.FactoryHistory.Selected", source=source,
            participants="Market.Replay.Book.fromAddresses", check="Market.FactoryHistory.admitsInputs")
    else:
        assert cover["inputAudit"] == dict(
            theorem="JournalReplay.Participants.InputAudit", source="journalInputs",
            participants="JournalReplay.Participants.derive", check="JournalReplay.Participants.inputCheck",
            policy="decoded")
    assert cover["required"] == cover["covered"] == len(entries(expected))
    assert cover["missing"] == [] and len(cover["targets"]) == len(expected)
    got = {t["address"]: t for t in cover["targets"]}
    assert got.keys() == expected.keys()
    for address, modes in expected.items():
        for kind, selectors in modes.items():
            assert sorted(got[address][kind]) == sorted(selectors), (address, kind, got[address])


def reject(work, args, missing):
    p = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", "verify", *args, "--cover"],
                       cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    reasons = [line.partition("missing coverage:")[2] for line in p.stdout.splitlines()
               if "missing coverage:" in line]
    assert p.returncode and any(set(re.findall(r"0x[0-9a-f]{8}|receive", line)) == missing
                                for line in reasons), p.stdout


def partial(work, args, label, sample):
    """Without --cover an incomplete journal is valid. Check why its witness fails."""
    report = hence(work, "verify", *args)
    assert "coverage" not in report
    data = report["replay"]
    if label == "rollback":
        index, = (i for i, t in enumerate(sample) if t["index"] == 142)
        parent = data["selected"]["execution"][index]
        assert parent["summary"]["keep"] and parent["summary"]["status"] == "reverted"
        assert any(c["target"] == data["addresses"]["poolB"] and c["status"] == "returned" and
                   c["input"][:10] == QUOTE for c in parent["receipt"]["children"])
    else:
        index, = (i for i, t in enumerate(sample) if t["input"] == PRICE)
        getter = data["journals"]["inputs"]["execution"]["calls"][index]
        assert getter["status"] == "returned" and not getter["keep"]


def run(work, out, linked, engine, source, replay, scenarios):
    history = [json.loads(line) for line in (replay / "history.jsonl").read_text().splitlines()]
    addresses = {t["role"]: t["to"] for t in history[:5] if t["type"] == "CREATE"}
    assert len(set(addresses.values())) == 5
    rows = history[5:]
    targets = [a for role, a in addresses.items() if role in ("pool", "poolA", "poolB")]
    expected = observed(rows, targets)
    args = (source, work / engine, "--engine", engine, "--trust", "native", "--replay", replay)
    cases = list(scenarios(rows, addresses))
    if linked:
        built = hence(work, "build", *args, "--cover")
        check(built, expected, engine, "workload")
    for label, sample, missing in [("recorded", rows, set()), *cases]:
        wanted = observed(sample, targets)
        assert entries(wanted) == entries(expected) - missing, label
        path = out / f"{engine}-{label}.json"
        path.write_text(json.dumps(list(requests(sample))) + "\n")
        assert len(read_requests(path)[0]) == len(sample)
        print(engine, label, len(sample), "requests,", len(entries(wanted)), "entries", flush=True)
        if not linked:
            continue
        selected = (*args, "--requests", path)
        if missing:
            if label in ("rollback", "discard"):
                partial(work, selected, label, sample)
            reject(work, selected, missing)
            continue
        report = hence(work, "verify", *selected, "--cover")
        check(report, wanted, engine, "selected")
        data = report["replay"]
        actual = data["selected"] if engine == "market" else data["journals"]["inputs"]
        assert actual["sha256"] == sha256(path.read_bytes()).hexdigest()
        if engine == "three-pool-linked":
            all_methods = actual["allMethods"]
            assert all_methods["methods"] == 38 and all_methods["frameGasMinimum"] == 0
            assert not all_methods["guaranteesSuccess"]
            assert all_methods["theorem"] == "JournalReplay.Participants.RowSettles"
            for name, extra in (("coinReads", 5), ("lpReads", 5), ("moveFrames", 0)):
                group = actual[name]
                assert group["gas"] == dict(externalCalls=True, denialExtra=extra)
                side = "Move" if name == "moveFrames" else "Read"
                assert group["funded"]["theorem"] == f"ThreePool.{side}Forecast.FundedAfter"
                assert group["funded"]["rule"] == f"ThreePool.{side}Forecast.fundedAfter"
                assert not any("predict" in p or "peer model" in p for p in group["requires"])
                assert any("pool" in p for p in group["requires"]) == (name != "lpReads")
                assert any("sender" in p for p in group["requires"]) == (name == "moveFrames")
                assert "revert bytes" in group["result"]
                assert "every pool storage slot" in group["result"]
        execution = actual["execution"]
        calls = [t["summary"] for t in execution] if engine == "market" else execution["calls"]
        for tx, call in zip(sample, calls, strict=True):
            assert call["keep"] == tx.get("keep", True)
            assert call["status"] == ("returned" if tx["ok"] else "reverted")
            assert call["output"] == tx["output"]

    if linked and engine == "three-pool-linked":
        from test_three_pool_budget import workload
        journal, _, _ = workload()
        payer = journal["requests"][-1]["from"]
        index = len(journal["requests"]) - 1
        journal["balances"][payer] -= 1
        gap = work / "short.json"
        gap.write_text(json.dumps(journal))
        hence(work, "verify", source, work / engine, "--engine", engine, "--trust", "native",
              "--requests", gap, "--cover",
              reject=f"Coverage reserve short by 1 wei for {payer} at request index {index} ")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=("market", "three-pool-linked"))
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--write", type=Path, metavar="DIR")
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        out = opts.write.resolve() if opts.write else work
        out.mkdir(parents=True, exist_ok=True)
        if opts.engine in (None, "market"):
            run(work, out, opts.linked, "market", SOURCE, MARKET, market)
        if opts.engine in (None, "three-pool-linked"):
            run(work, out, opts.linked, "three-pool-linked", THREE, POOL, three_pool)
