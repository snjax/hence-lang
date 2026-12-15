"""Replay the existing Fixed Treasury history against external compilers on Cancun."""
from collections import Counter
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_compare import ROOT, digest
from collection import TRUE, TokenFixture, check_call, create, encode, suite
from count_cache import deploy
from deposits import callback
from fixed_profile import canonical, package, references, static_observation
from run import chain, execute, hexfile, isolated
from scenario import word
from treasury import measure

ABI = {"stored()": ("view", ["uint256"]), "fund(uint256)": ("nonpayable", []),
       "withdraw(uint256)": ("nonpayable", []), "pay(address,uint256)": ("nonpayable", [])}
METHODS = tuple(sig.split("(")[0] for sig in ABI)


def surface(abi):
    ctor, = (x for x in abi if x["type"] == "constructor")
    assert ctor["stateMutability"] == "nonpayable" and [p["type"] for p in ctor["inputs"]] == ["address"]
    assert not ctor.get("outputs")
    return canonical([x for x in abi if x != ctor])


def workload(rpc, path, abi, init):
    """Keep the integration test as the single source for senders, arguments, logs and results."""
    with isolated(rpc):
        assert rpc.call("eth_blockNumber") == "0x0"
        receipts = measure(rpc, path, abi, init)
        direct = {int(row["block"]): row for row in csv.DictReader(receipts.splitlines(), delimiter="\t")}
        start, = (i for i, row in direct.items() if row["method"] == "deploy" and row["status"] == "success")
        history = []
        for i in range(start+1, int(rpc.call("eth_blockNumber"), 16)+1):
            t, = rpc.call("eth_getBlockByNumber", hex(i), True)["transactions"]
            tx = {k: t[k] for k in ("from", "gas", "value", "to") if t.get(k)}
            tx["data"] = t["input"]
            receipt = rpc.call("eth_getTransactionReceipt", t["hash"])
            history.append((i, tx, direct.get(i), observation(rpc, receipt)))
    return history


def observation(rpc, receipt):
    def frame(t):
        return ([t.get(k) for k in ("type", "from", "to", "input", "value", "output", "error")],
                [frame(c) for c in t.get("calls", [])])
    top = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    return receipt["status"], chain.logs(receipt), frame(top)


def guard(rpc, tx, method, authorized, ok):
    trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
    ops = [s for s in trace["structLogs"] if s["depth"] == 1 and s["op"] in
           ("TLOAD", "TSTORE", "CALL", "STATICCALL", "SSTORE")]
    expected = ["TLOAD"]
    if method != "stored":
        expected += ["TSTORE"] + (["CALL"] if authorized else [])
        if ok:
            expected += ["SSTORE", "TSTORE"] if method == "fund" else ["TSTORE"]
    assert [s["op"] for s in ops] == expected, (tx, [s["op"] for s in ops])
    stores = [s["stack"] for s in ops if s["op"] == "TSTORE"]
    assert all(s[-1] == ops[0]["stack"][-1] and int(s[-2], 16) == 1-i for i, s in enumerate(stores))
    return sum(s["gasCost"] for s in ops if s["op"].startswith("T"))


def controls(f, init, rt, code):
    """Callback attempts from an independent peer, plus strict acknowledgement controls."""
    tags, rpc = f.tags, f.rpc
    peer = create(rpc, f.deployer, code)
    probe, _ = deploy(rpc, f.base, init+bytes.fromhex(word(peer)), rt)
    last = 0
    for n, (value, size, reverted) in enumerate(((1, 32, False), (0, 32, False), (2, 32, False),
                                               (1, 0, False), (256, 31, False), (1, 33, False),
                                               (1, 32, True)), 1):
        execute(rpc, dict(f.base, to=peer, data="0x"+encode((value, size, reverted))), (True, "0x"))
        result = "0x"+encode((value, 0))[:2*size]
        ok = not reverted and result == TRUE
        for name in ("fund", "withdraw", "pay"):
            dst = f.deployer if name != "pay" else peer
            args = (dst, n) if name == "pay" else (n,)
            request = (tags["transferFrom"]+encode((f.deployer, probe, n)) if name == "fund"
                       else tags["transfer"]+encode((dst, n)))
            amount = n if name == "fund" else 0  # callback logs calldata word at offset 68
            log = dict(address=peer, topics=["0x"+word(0), "0x"+word(amount)], data="0x")
            child, = f.send(f.deployer, probe, tags[name]+encode(args), ok=ok, logs=[log] if ok else [])
            read, pay = check_call(child, "CALL", probe, peer, request, result, not reverted)
            assert not check_call(read, "STATICCALL", peer, probe, tags["stored"], ok=False)
            assert not check_call(pay, "CALL", peer, probe, tags["fund"]+word(987), ok=False)
            if name == "fund" and ok:
                last = n
            assert rpc.query(dict(f.base, to=probe, data=tags["stored"])) == (True, "0x"+word(last))


def replay(f, history, init, rt, mock):
    rpc = f.rpc
    _, payer, manager, helper = rpc.call("eth_accounts")[:4]
    base = {**f.base, "from": manager}
    arg = bytes.fromhex(word(f.token))
    client, paid = deploy(rpc, base, init+arg, rt)
    extra = rpc.query(dict(base, data="0x"+(init+arg+b"\xff").hex()))
    assert extra in ((True, "0x"+rt.hex()), (False, "0x"))
    for data, value in ((arg[:-1], 0), (b"\x01"+arg[1:], 0), (arg, 1)):
        assert rpc.query(dict(base, data="0x"+(init+data).hex(), value=hex(value))) == (False, "0x")
    gas, transient, cases, malformed = {}, {}, {}, []
    dirty_static = set()
    for i, tx, row, expected in history:
        assert (tx.get("to") == client) == bool(row)
        key = None
        if row:
            name, ok = row["method"], row["status"] == "success"
            # Keep exhaustive malformed prefixes out of the operational score.
            size = {"stored": 4, "pay": 68, "fund": 36, "withdraw": 36}.get(name)
            clean = name != "pay" or int(tx["data"][10:74] or "0", 16) < 2**160
            if size and int(row["input_bytes"]) >= size and clean and not int(tx["value"], 16):
                key = f"{i}.{name}"
                authorized = name == "fund" or tx["from"] == manager
                transient[key] = guard(rpc, tx, name, authorized, ok)
                if name != "stored":
                    static_observation(rpc, tx, helper, dict(mode="update", status=True, output="0x"), "guarded")
                cases[key] = dict(target=client, method=name, caller=tx["from"], data=tx["data"], ok=ok)
            else:
                assert not ok
                if not clean and int(row["input_bytes"]) >= size:
                    dirty_static.add(static_observation(rpc, tx, helper,
                                     dict(mode="update", status=False, output="0x"), "guarded"))
        receipt = rpc.send(tx)
        actual = observation(rpc, receipt)
        assert actual == expected, (i, tx, actual, expected)
        if row:
            used = int(receipt["gasUsed"], 16)
            if init == f.init:
                assert used == int(row["gas"])
            if key:
                gas[key] = used
            else:
                malformed.append(used)
    rpc.check([("eth_getStorageAt", [client, hex(i), "latest"], "0x"+word(v))
               for i, v in enumerate((f.token, manager, 20))] +
              [("eth_call", [dict(to=f.token, data=f.tags[k]+encode(args)), "latest"], "0x"+word(n))
               for k, args, n in (("allowance", (payer, client), 0), ("balanceOf", (payer,), 20),
                                  ("balanceOf", (client,), 0), ("balanceOf", (manager,), 12),
                                  ("balanceOf", (helper,), 65), ("balanceOf", (2**160-1,), 3))], "final state")
    controls(f, init, rt, mock)
    dirty, = dirty_static
    return dict(client=client, deploy=paid, gas=gas, transient=transient, dirty_pay_static=dirty,
                malformed_count=len(malformed),
                malformed_gas=sum(malformed), accepts_extra_constructor_byte=extra[0]), cases


def compare(rpc, path):
    abi = json.loads((path / "abi.json").read_bytes())
    history = workload(rpc, path, abi, hexfile(path / "creation.hex"))
    f = TokenFixture(rpc, path, ABI)
    ids = {sig: f.tags[name][2:] for sig, name in zip(ABI, METHODS)}
    files, builds = references("Treasury", False, abi, ids, normalize=surface)
    mock = callback(dict(deposited=f.tags["stored"], deposit=f.tags["fund"]))

    def run(init, rt, labels):
        print(" ".join(labels), flush=True)
        with isolated(rpc):
            row, cases = replay(f, history, init, rt, mock)
        return dict(labels=labels, init_bytes=len(init), runtime_bytes=len(rt),
                    init_sha256=digest(init), runtime_sha256=digest(rt), **row), cases

    default, cases = run(f.init, f.runtime, ["fixed"])
    rows = [default]
    for (init, rt), labels in builds.items():
        row, observed = run(init, rt, labels)
        assert observed == cases
        rows.append(row)

    # Keep the in-sample optimization separate from the unprofiled baseline.
    weights = Counter(c["method"] for c in cases.values())
    with TemporaryDirectory() as tmp:
        weighted = Path(tmp) / "Treasury"
        _, facts, other, init, rt = package("Treasury", weighted, False, "fixed",
                                           expected_calls=len(cases), call_weights=dict(weights))
        assert abi == other
        assert (path / "assumptions.json").read_bytes() == (weighted / "assumptions.json").read_bytes()
    row, observed = run(init, rt, ["fixed/weighted"])
    assert observed == cases
    row.update(expected_calls=len(cases), call_weights=weights, native_decide_facts=facts)
    print(f"Weighted: {len(rt)} B, {row['deploy']} deploy, {sum(row['gas'].values())} calls")
    return dict(cases=cases, peer=f.token, mock_runtime_sha256=digest(mock), weighted=row,
                peer_sha256={k: digest(hexfile(ROOT / f"backend/token.{k}.hex")) for k in ["creation", "runtime"]},
                references=files, measurements=rows)


if __name__ == "__main__":
    suite("Treasury", METHODS, surface, compare, directory="treasury_compare")
