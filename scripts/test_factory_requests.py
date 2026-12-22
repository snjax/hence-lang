"""Construct the live V1 factory workloads from the five-deployment replay.

--write DIR keeps the complete request file. --linked exercises the CLI on
both workloads, checks the moved packages and tests three independent failures.
--edit rebuilds the factory and its exchanges after a fee change.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from service_requests import frame_inputs
from test_hence_replay import MARKET, SOURCE, hence
from test_protocol_cover import check, entries, observed, requests

EXAMPLE = SOURCE / "Factory.requests.json"
# CREATE by the third deployment at nonces 1 and 2. The Lean publication
# check independently derives these two addresses from the factory ledger.
POOLS = ("0x75537828f2ce51be7289709686a69cbfdbb714f1", "0xe451980132e65465d0a498c53f0b5227326dd73f")
# Canonical bytes of the independent full journal after deployment field renaming.
FULL_DIGEST = "2abc03860f2086dfebf26547fb774a62337569fa36dd9c286a8b0de0cd0cc85b"
FLAGS = ("--engine", "market-factory", "--trust", "native")


def encode(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()


def input_controls(work, data):
    from factory_requests import parse
    from unittest import TestCase

    raw, target, _, summary = parse(EXAMPLE)
    assert target == data["deployments"][-1]["to"]
    assert summary["sha256"] == sha256(raw).hexdigest()
    path = work / "invalid.json"

    def reject(buf):
        path.write_bytes(buf)
        with TestCase().assertRaises(ValueError):
            parse(path)

    reject(b'{"requests":[],' + encode(data)[1:])
    reject(encode(data | {"receipts": []}))
    for section, edits in (
        ("deployments", ({"ok": True}, {"gasLimit": 2**64}, {"accessList": 0})),
        ("registrations", ({"keep": False}, {"children": []}, {"pool": "0x01"})),
        ("requests", ({"output": "0x"}, {"logs": []}, {"frameGas": True})),
    ):
        reject(encode(data | {section: []}))
        first, *rest = data[section]
        for edit in edits:
            reject(encode(data | {section: [first | edit, *rest]}))


def retarget(data, words):
    """Only replace complete zero-padded address words after the selector."""
    chunks = (data[i:i+64] for i in range(10, len(data), 64))
    return data[:10] + "".join(words.get(chunk, chunk) for chunk in chunks)


def workload(source=MARKET):
    history = [json.loads(line) for line in (source / "history.jsonl").read_text().splitlines()]
    opening = json.loads((source / "inputs.json").read_bytes())["initialBalances"]
    assert [t["role"] for t in history[:5]] == ["tokenA", "tokenB", "poolA", "poolB", "registry"]
    a, b, factory, other, registry = [t["to"] for t in history[:5]]
    moved = {factory: POOLS[0], other: POOLS[1], registry: factory}
    words = {old[2:].zfill(64): new[2:].zfill(64) for old, new in moved.items()}
    for old, new in words.items():
        dirty = "ff" + old[2:]
        assert retarget("0x12345678" + dirty + old + old[24:], words) == "0x12345678" + dirty + new + old[24:]

    deployments = [{k: t[k] for k in ("from", "to", "gasLimit", "timestamp")} |
                   {"gasPrice": t["effectiveGasPrice"]} for t in history[:3]]
    registrations = [
        {"pool": pool, "from": deployments[0]["from"], "to": factory, "frameGas": 950000,
         "timestamp": t["timestamp"], "keep": True, "gasPrice": 7, "input": "0x1648f38e" + token[2:].zfill(64)}
        for token, pool, t in zip((a, b), POOLS, history[3:5], strict=True)]
    # Registration replaces both registry-forwarded setup calls. The new
    # factory takes the old pool A address, so remap each address only once.
    rows = [t | {"to": moved.get(t["to"], t["to"]), "input": retarget(t["input"], words)}
            for t in history[5:] if t["role"] != "registry"]
    data = dict(balances={moved.get(k, k): v for k, v in opening.items()}, deployments=deployments,
                registrations=registrations, requests=list(requests(rows)))
    expected = {moved[site]: calls for site, calls in observed(history[5:], [factory, other]).items()}
    assert len(rows) == 166 and len(entries(expected)) == 35
    assert sha256(encode(data)).hexdigest() == FULL_DIGEST
    return data, expected, {t["index"]: r for t, r in zip(rows, data["requests"], strict=True)}


def smoke(data, calls):
    # With the intervening swaps removed, price the route at the two initial
    # reserves. The first attempt fails at the second pool by one token unit.
    def buy(amount, x, y):
        return amount * 997 * y // (x * 1000 + amount * 997)

    eth = buy(10**15, 500 * 10**18, 5 * 10**18)
    tokens = buy(eth, 10 * 10**18, 200 * 10**18)
    selected = [calls[n] for n in (17, 18, 19, 32, 40, 41)]
    for n, minimum in ((135, tokens + 1), (136, tokens)):
        payload = calls[n]["input"]
        assert payload[:10] == "0xddf7e1a7" and int(payload[10:74], 16) == 10**15
        selected.append(calls[n] | {"input": payload[:74] + f"{minimum:064x}{eth:064x}" + payload[202:]})
    return data | {"requests": selected}


def without_receive(data):
    # Keep the trade and its effect on reserves via ethToTokenSwapInput(1, now).
    # The reverting zero-value empty call cannot supply receive coverage.
    rows = data["requests"]
    paid, = (r for r in rows if r["input"] == "0x" and r["value"])
    named = paid | {"input": f"0xf39b5b9b{1:064x}{paid['timestamp']:064x}"}
    return data | {"requests": [named if r is paid else r for r in rows]}


def linked(work, path, data, expected=None):
    name = path.stem
    out = work / name
    flags = (*FLAGS, "--requests", path) + (("--cover",) if expected else ())
    built = hence(work, "build", SOURCE, out, *flags)
    moved = out.rename(work / ("moved-" + name))
    assert (moved / "Certificate.lean").is_file()
    assert (moved / "requests.json").read_bytes() == path.read_bytes()
    verified = hence(work, "verify", SOURCE, moved, *flags)
    for report in (built, verified):
        selected = report["replay"]["selected"]
        assert selected["theorem"] == "Market.FactoryHistory.Selected"
        assert selected["sha256"] == sha256(path.read_bytes()).hexdigest()
        assert selected["inputAudit"] is True
        for key in ("deployments", "registrations", "requests"):
            assert selected[key] == len(data[key])
        assert report["transactions"] == len(data["requests"]) + len(data["registrations"])
        results = [r["summary"] for r in selected["execution"]]
        assert [row["keep"] for row in results] == [q["keep"] for q in data["requests"]]
        statuses = [r["status"] for r in results]
        if expected:
            history = [json.loads(line) for line in (MARKET / "history.jsonl").read_text().splitlines()]
            assert statuses == ["returned" if t["ok"] else "reverted" for t in history[5:]
                                if t["role"] != "registry"]
            check(report, expected, "market-factory", "selected")
        else:
            assert "coverage" not in report
            assert statuses == ["returned"] * 6 + ["reverted", "returned"]
            assert int(results[-1]["output"], 16) == 198801205980194
            assert results[-2]["logs"] == 0
    assert built == verified
    if expected:
        hence(work, "verify", SOURCE, moved, *FLAGS, "--requests", EXAMPLE, "--cover",
              reject="Different factory input requests.json")
        partial = work / "partial.json"
        partial.write_bytes(encode(without_receive(data)))
        hence(work, "build", SOURCE, work / "partial", *FLAGS, "--requests", partial, "--cover",
              reject="missing coverage: receive")
    else:
        first, second = data["registrations"]
        wrong = work / "wrong.json"
        wrong.write_bytes(encode(data | {"registrations": [first | {"pool": "0x" + "ab" * 20}, second]}))
        hence(work, "build", SOURCE, work / "wrong", *FLAGS, "--requests", wrong,
              reject="factory input audit failed")


def routed(short, net):
    """Replay two consecutive routed swaps against the smoke deposits."""
    x, y, z, w = 500 * 10**18, 5 * 10**18, 10 * 10**18, 200 * 10**18

    def buy(n, reserve, available):
        return n * net * available // (1000 * reserve + n * net)

    for request in short["requests"][-2:]:
        data = request["input"]
        amount, minimum, lower = (int(data[i:i + 64], 16) for i in (10, 74, 138))
        eth = buy(amount, x, y)
        value = buy(eth, z, w)
        if eth < lower or value < minimum:
            yield None
        else:
            x, y, z, w = x + amount, y - eth, z + eth, w - value
            yield value


def edit(work, short):
    from verify_atomic_factory import SOURCES
    source = work / "edited"
    source.mkdir()
    for name in SOURCES:
        raw = (SOURCE / name).read_bytes()
        if name == "Exchange.hence":
            raw = raw.replace(b"997", b"998")
        (source / name).write_bytes(raw)
    flags = (*FLAGS, "--requests", EXAMPLE)
    out = work / "edited-package"
    built = hence(work, "build", source, out, *flags)
    moved = out.rename(work / "edited-moved")
    assert built == hence(work, "verify", source, moved, *flags)
    assert built["swapFee"] == {"net": 998, "scale": 1000}
    assert built["trust"]["policy"] == "native"
    rows = built["replay"]["selected"]["execution"]
    results = [row["summary"] for row in rows]
    assert [r["status"] for r in results] == ["returned"] * 8
    assert [int(r["output"], 16) for r in results[-2:]] == list(routed(short, 998))
    hence(work, "verify", SOURCE, moved, *flags, reject="Different factory input Exchange.hence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, metavar="DIR")
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--edit", action="store_true")
    args = parser.parse_args()
    data, expected, calls = workload()
    short = smoke(data, calls)
    assert json.loads(EXAMPLE.read_bytes()) == short
    assert list(routed(short, 997)) == [None, 198801205980194]
    assert list(routed(short, 998)) == [199200203992177, 199199010789305]
    frame_inputs([{k: v for k, v in r.items() if k != "pool"} for r in data["registrations"]], b"")
    for case in (short, data, without_receive(data)):
        frame_inputs(case["requests"], b"")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        input_controls(work, short)
        dest = args.write.resolve() if args.write else work
        dest.mkdir(parents=True, exist_ok=True)
        full = dest / "Factory.full.json"
        full.write_bytes(encode(data))
        print("Factory, 3 deployments, 2 registrations, 8 smoke and 166 full requests, 35 entries", flush=True)
        if args.edit:
            edit(work, short)
        if args.linked:
            linked(work, EXAMPLE, short)
            linked(work, full, data, expected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
