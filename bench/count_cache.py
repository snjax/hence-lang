"""Measure the Fixed CountCache, using one unchanged Count peer for every compiler."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from auto_compare import ROOT, digest
from fixed_profile import RESULTS, SOURCES, canonical, package, static_observation
from inventory import raw
from run import chain, check_gas_schedule, execute, isolated, toolchain, word

sys.path.insert(0, str(ROOT / "scripts"))
from test_oracle_cache import callback
from backend.constructor import creation

OUT = RESULTS / "count_cache"
COMPILERS = ("fixed", "solc", "solar", "lithe")


def surface(abi):
    ctor, = (x for x in abi if x["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable" and [x["type"] for x in ctor["inputs"]] == ["address"]
    assert not ctor.get("outputs")
    assert canonical([x for x in abi if x != ctor]) == [
        ("function", "cached", (), ("uint256",), "view", None),
        ("function", "refresh", (), (), "nonpayable", None)]


def packages(root, verify):
    rows = {}
    for name, folder in [("Count", "CountFixed"), ("CountCache", "CountCache")]:
        path = root / folder
        source, native, abi, init, rt = package(name, path, verify, "fixed")
        info = dict(source_sha256=source, native_decide_facts=native, init_sha256=digest(init),
                    runtime_sha256=digest(rt))
        if name == "Count":
            assert canonical(abi) == [
                ("function", "count", (), ("uint256",), "view", None),
                ("function", "increase", (("uint256", None),), (), "nonpayable", None)]
        else:
            surface(abi)
            info["assumptions"] = json.loads((path / "assumptions.json").read_bytes())
        rows[name] = (init, rt), info
    return rows


def references(tags):
    images = {}
    expected = {m+"()": tags[m][2:] for m in ("cached", "refresh")}
    for label, (init, rt, ids) in toolchain.builds("CountCache", SOURCES, check_abi=surface):
        assert ids == expected, ids
        images.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(label)
    assert len({s for labels in images.values() for s in labels}) == 17
    return images


def history(tags):
    # Each sequence starts with a fresh deployment. Independent transactions
    # keep the peer account cold. A read after a peer increment must be stale.
    real, mock = {}, {}

    def step(table, key, data, saved, *, value=0, rejected=False, increase=None, reply=None, mode=None):
        table[key] = dict(data=data, saved=saved, value=value, ok=not rejected,
                          increase=increase, reply=reply, mode=mode)

    read, update = tags["cached"], tags["refresh"]
    step(real, "cached.empty", read, 0)
    step(real, "refresh.zero", update, 0, reply=raw(0))
    step(real, "refresh.first", update, 42, increase=42, reply=raw(42))
    step(real, "cached.hit", read, 42)
    step(real, "refresh.same", update, 42, reply=raw(42))
    step(real, "cached.stale", read, 42, increase=1)
    step(real, "refresh.rewrite", update, 43, reply=raw(43))
    step(real, "refresh.trailing", update+"ff00", 43, reply=raw(43))
    step(real, "cached.trailing", read+"ff", 43)
    for name in ("refresh", "cached"):
        step(real, name+".value", tags[name], 43, value=1, rejected=True)
        step(real, name+".short", tags[name][:-2], 43, rejected=True)
    step(real, "unknown", "0xffffffff", 43, rejected=True)
    step(real, "empty", "0x", 43, rejected=True)
    for mode in (32, 0, 31, 33, 64, 255):
        # The mock adds the success bit of the nested cached() to the word.
        # The callback must fail. Mode 255 reverts with one full word.
        reply = raw(99) if mode == 255 else "0x"+word(mode).hex().ljust(2*mode, "0")[:2*mode]
        key = "revert" if mode == 255 else str(mode)+"B"
        step(mock, "callback."+key, update, 32, rejected=mode != 32, reply=reply, mode=mode)
    return real, mock


def inspect(rpc, tx, case, peer, tags):
    ok, mode = case["ok"], case["mode"]
    reading = ok and case["reply"] is None
    output = raw(case["saved"]) if reading else "0x"
    assert rpc.query(tx) == (ok, output), (tx, case)
    trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
    assert trace["failed"] != ok
    receipt = rpc.send(tx)
    assert receipt["status"] == hex(int(ok)) and receipt["logs"] == []
    txid = receipt["transactionHash"]
    tree = rpc.call("debug_traceTransaction", txid, {"tracer": "callTracer"})
    assert tree.get("output", "0x") == output and tree.get("error") == (None if ok else "execution reverted")
    if case["reply"] is None:
        assert not tree.get("calls")
    else:
        call, = tree["calls"]
        assert (call["type"], call["from"], call["to"], call["input"]) == (
            "STATICCALL", tx["to"], peer, tags["count"])
        assert call.get("error") == ("execution reverted" if mode == 255 else None)
        assert call.get("output", "0x") == case["reply"], call
        if mode is None:
            assert not call.get("calls")
        else:
            nested, = call["calls"]
            assert (nested["type"], nested["from"], nested["to"], nested["input"]) == (
                "STATICCALL", peer, tx["to"], tags["cached"])
            assert nested.get("error") == "execution reverted" and nested.get("output", "0x") == "0x"
            assert not nested.get("calls")
    # Inspect the transient guard in the same pre-state as the signed transaction.
    ops = [x for x in trace["structLogs"] if x["depth"] == 1 and
           x["op"] in ("TLOAD", "TSTORE", "STATICCALL", "SSTORE")]
    names = [x["op"] for x in ops]
    if reading:
        assert names == ["TLOAD"], (names, trace["structLogs"][:5])
    elif case["reply"] is not None:
        assert names == ["TLOAD", "TSTORE", "STATICCALL"] + (["SSTORE", "TSTORE"] if ok else [])
        key = ops[0]["stack"][-1]
        assert ops[1]["stack"][-1] == key and int(ops[1]["stack"][-2], 16) == 1
        if ok:
            assert ops[-1]["stack"][-1] == key and int(ops[-1]["stack"][-2], 16) == 0
    else:
        assert names in ([], ["TLOAD"])
    transient = sum(x["gasCost"] for x in ops if x["op"].startswith("T"))
    return int(receipt["gasUsed"], 16), transient


def deploy(rpc, base, init, rt):
    receipt = execute(rpc, dict(base, data="0x"+init.hex()), (True, "0x"+rt.hex()))
    address = receipt["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == "0x"+rt.hex()
    return address, int(receipt["gasUsed"], 16)


def measure(rpc, users, tags, peer_image, cache_image, cases, mock):
    owner, user, helper = users
    base = {"from": owner, "gas": hex(2_000_000)}
    peer, peer_gas = deploy(rpc, base, *peer_image)
    init, rt = cache_image
    arg = word(int(peer, 16))
    cache, paid = deploy(rpc, base, init+arg, rt)
    gas, transient = {}, {}
    info = dict(cache=cache, peer=peer, peer_deploy=peer_gas, deploy=paid)
    if not mock:
        extra = rpc.query(dict(base, data="0x"+(init+arg+b"\xff").hex()))
        assert extra in ((True, "0x"+rt.hex()), (False, "0x"))
        info["accepts_extra_constructor_byte"] = extra[0]
        for name, data, value in [("value", arg, 1), ("dirty", b"\x01"+arg[1:], 0), ("short", arg[:-1], 0)]:
            tx = dict(base, data="0x"+(init+data).hex(), value=hex(value))
            gas["deploy."+name] = int(execute(rpc, tx, (False, "0x"))["gasUsed"], 16)

    def state(saved):
        rpc.check([("eth_getStorageAt", [cache, raw(0), "latest"], raw(saved)),
                   ("eth_getStorageAt", [cache, raw(1), "latest"], raw(int(peer, 16))),
                   ("eth_getBalance", [cache, "latest"], "0x0"),
                   ("eth_call", [dict(to=cache, data=tags["cached"]), "latest"], raw(saved))], "cache")

    state(0)
    total = 0
    for key, case in cases.items():
        if mock:
            execute(rpc, dict(base, to=peer, data=raw(case["mode"])), (True, "0x"))
        elif case["increase"] is not None:
            total += case["increase"]
            data = tags["increase"]+word(case["increase"]).hex()
            execute(rpc, dict(base, to=peer, data=data), (True, "0x"))
        tx = {"from": user, "to": cache, "data": case["data"], "gas": base["gas"], "value": hex(case["value"])}
        if not case["value"]:
            view = case["ok"] and case["reply"] is None
            # Static entry into refresh must fail at TSTORE before reaching a peer.
            expected = dict(mode="view" if view else "update" if case["reply"] is not None else "invalid",
                            output=raw(case["saved"]) if view else "0x", status=view or case["reply"] is not None)
            static_observation(rpc, tx, helper, expected, "guarded")
        gas[key], transient[key] = inspect(rpc, tx, case, peer, tags)
        state(case["saved"])
        if not mock:
            assert rpc.query(dict(base, to=peer, data=tags["count"])) == (True, raw(total))
    return info, gas, transient


def compare(rpc, inputs):
    users = rpc.call("eth_accounts")[:3]
    tags = {sig.split("(")[0]: rpc.keccak(sig.encode())[:10]
            for sig in ("cached()", "refresh()", "count()", "increase(uint256)")}
    real, mock = history(tags)
    code = callback(tags["cached"])
    probe = creation(code, [], []), code
    peer = inputs["Count"][0]
    images = {inputs["CountCache"][0]: ["fixed"]}
    for image, labels in references(tags).items():
        images.setdefault(image, []).extend(labels)
    rows = []
    for (init, rt), labels in images.items():
        print(" ".join(labels), flush=True)
        with isolated(rpc):
            info, gas, transient = measure(rpc, users, tags, peer, (init, rt), real, False)
        with isolated(rpc):
            other, failures, locks = measure(rpc, users, tags, probe, (init, rt), mock, True)
        assert (info["peer"], info["cache"], info["deploy"]) == (other["peer"], other["cache"], other["deploy"])
        assert not rows or all(info[k] == rows[0][k] for k in ("peer", "cache", "peer_deploy"))
        rows.append(dict(labels=labels, init_bytes=len(init), runtime_bytes=len(rt),
                         init_sha256=digest(init), runtime_sha256=digest(rt), **info,
                         gas=gas | failures, transient=transient | locks))
    return dict(users=users, tags=tags, real=real, mock=mock, mock_runtime_sha256=digest(code),
                references={ext: digest((SOURCES / ("CountCache."+ext)).read_bytes()) for ext in ("sol", "lithe")},
                packages={k: v[1] for k, v in inputs.items()}, measurements=rows)


def tables(test):
    data = test["measurements"]
    groups = {kind: [(s, row) for row in data for s in row["labels"] if s.split("/")[0] == kind]
              for kind in COMPILERS}
    # Only the real Count history contributes to the aggregate. No setup gas.
    summary = ["setting\truntime_B\tdeploy\trefresh\tcached\treverts\ttotal\tfixed_minus_setting"]

    def score(row):
        return row["deploy"] + sum(row["gas"][name] for name in test["real"])

    for group in groups.values():
        label, best = min(group, key=lambda x: (score(x[1]), x[1]["runtime_bytes"], x[0]))
        success = [sum(best["gas"][name] for name, c in test["real"].items()
                       if c["ok"] and name.startswith(op+".")) for op in ("refresh", "cached")]
        failures = score(best) - best["deploy"] - sum(success)
        summary.append("\t".join(map(str, [label, best["runtime_bytes"], best["deploy"], *success, failures,
                                           score(best), score(data[0])-score(best)])))
    cases = test["real"] | test["mock"]
    calls = ["transaction\toutcome\tfixed\tsolc\tsolar\tlithe\tfixed_minus_best\tfixed_lock_gas"]
    for key in ["deploy", *data[0]["gas"]]:
        ok = key == "deploy" or key in cases and cases[key]["ok"]
        fees = [min(row["deploy"] if key == "deploy" else row["gas"][key] for _, row in group)
                for group in groups.values()]
        calls.append("\t".join(map(str, [key, "success" if ok else "revert", *fees, fees[0]-min(fees[1:]),
                                         data[0]["transient"].get(key, 0)])))
    return "\n".join(summary)+"\n", "\n".join(calls)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("--packages", type=Path, help="verify CountFixed and CountCache packages instead of building")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    tools = toolchain.activate()
    with TemporaryDirectory() as tmp:
        inputs = packages(args.packages.resolve() if args.packages else Path(tmp), bool(args.packages))
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            report = dict(tools=tools, hardfork="Cancun", **compare(rpc, inputs))
    summary, calls = tables(report)
    print(summary+calls, end="")
    for name, text in [("measurements.json", json.dumps(report, indent=2)+"\n"),
                       ("summary.tsv", summary), ("calls.tsv", calls)]:
        path = OUT / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif path.read_text() != text:
            raise SystemExit(f"measurement differs from {path}")


if __name__ == "__main__":
    main()
