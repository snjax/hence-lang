"""Check LP exhaustion before and after owner() using deployments and request inputs.

    python3 -B scripts/test_three_pool_exhaustion.py .work/BareThreePool02
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from time import sleep

from gas_meter import intrinsic
from test_hence_replay import THREE, hence
from test_three_pool_empty import deploy_pool
from test_three_pool_limits import curve, toolchain
from test_three_pool_queries import rename
from anvil_history import record


def frame_gas(tx):
    return tx["gasLimit"] - intrinsic(bytes.fromhex(tx["input"][2:]))


def history(package):
    name, handoff = "0x06fdde03", "0x1652e9fc"
    change = rename(b"right", b"R")
    short, unknown, balance = change[:10], "0xdeadbeef", "0x70a08231"
    methods = {handoff: "set_minter", name: "name", short: "set_name",
               unknown: "unknown", balance: "balanceOf"}
    # An empty REVERT can consume exactly the limit too. Check the trace exit
    # rather than inferring it from the receipt status or the remaining gas.
    probes = [(data, limit, error) for data in (short, unknown, balance)
              for limit, error in ((80, "out of gas"), (81, "execution reverted"))]
    probes.append((change, 500, "out of gas"))
    # At 8000 owner() succeeds before a failing SLOAD. At 21000 two LP
    # stores finish before the third runs out of gas. Both must roll back.
    partial = {8000: (0, "SLOAD"), 21000: (2, "SSTORE")}
    probes.extend((change, limit, "out of gas") for limit in partial)
    with curve.anvil("--steps-tracing") as node:
        codes, lp, pool = deploy_pool(node, package)
        node.tx(lp, handoff + curve.words(pool))
        node.tx(lp, name)

        def root():
            return node.rpc("eth_getProof", lp, [], "latest")["storageHash"]

        before = root()
        for data, limit, _ in probes:
            node.timestamp += 10
            node.rpc("evm_setNextBlockTimestamp", node.timestamp)
            gas = intrinsic(bytes.fromhex(data[2:])) + limit
            h = node.rpc("eth_sendTransaction", {"from": node.sender, "to": lp, "data": data, "gas": hex(gas)})
            for _ in range(200):
                if node.rpc("eth_getTransactionReceipt", h):
                    break
                sleep(0.01)
            else:
                raise TimeoutError(h)
            if limit in partial:
                steps = node.rpc("debug_traceTransaction", h, {"disableStorage": True})["structLogs"]
                stores = sum(s["op"] == "SSTORE" and s["depth"] == 1 for s in steps[:-1])
                assert (stores, steps[-1]["op"]) == partial[limit]
                assert root() == before
        node.tx(lp, name)
        node.tx(lp, change)
        assert root() != before
        node.tx(lp, name)
        rows, gas = record(node.rpc, tuple(codes), codes, methods)

    def check_owner(call):
        child, = call["children"]
        assert (child["type"], child["from"], child["to"], child["input"]) == ("STATICCALL", lp, pool, "0x8da5cb5b")
        assert child["error"] is None and child["output"] == "0x" + curve.words(node.sender)

    calls = rows[len(codes):]
    for i, (data, limit, error) in enumerate(probes, 2):
        call = calls[i]
        assert (call["input"], frame_gas(call), call["error"]) == (data, limit, error), call
        assert not call["ok"] and call["output"] == "0x" and not call["logs"]
        assert gas[len(codes)+i] == call["gasLimit"]
        if limit in partial:
            check_owner(call)
        else:
            assert not call["children"]
    assert calls[1]["output"] == calls[-3]["output"] != calls[-1]["output"]
    assert calls[-1]["output"] == "0x" + curve.words(32, 5) + b"right".hex().ljust(64, "0")
    check_owner(calls[-2])
    return rows[:len(codes)], calls, gas


def test(work, package):
    deployments, calls, gas = history(package)
    creates = [{k: t[k] for k in ("role", "from", "to", "input", "gasLimit", "timestamp")}
               for t in deployments]
    # Discard the short writer OOG and one unknown-selector revert. Both still count.
    requests = [{k: t[k] for k in ("from", "to", "input", "timestamp")} |
                dict(frameGas=frame_gas(t), keep=i not in (2, 5))
                for i, t in enumerate(calls)]
    path = work / "inputs.json"
    path.write_text(json.dumps(dict(deployments=creates, requests=requests)))
    delivery = hence(work, "verify", THREE, package, "--engine", "three-pool-linked", "--trust", "native",
                   "--requests", path)
    scenario = delivery["scenario"]
    assert scenario["certificateSHA256"] == delivery["trust"]["sourceProofSHA256"]
    report = scenario["journals"]["inputs"]
    assert report["sha256"] == sha256(path.read_bytes()).hexdigest()
    statuses = {None: "returned", "execution reverted": "reverted", "out of gas": "exception"}
    assert report["execution"]["deployGas"] == gas[:len(creates)]
    assert report["execution"]["calls"] == [
        dict(status=statuses[t["error"]], output=t["output"], keep=r["keep"],
             children=len(t["children"]), logs=len(t["logs"]), gasUsed=cost)
        for t, r, cost in zip(calls, requests, gas[len(creates):], strict=True)]
    lp = report["lp"]
    assert lp["combined"]["covered"] and lp["setName"] == 6 and lp["malformed"] == 4
    d = lp["dialogues"]
    assert d["theorem"] == "JournalReplay.Dialogues" and d["includesDiscarded"]
    assert (d["exhaustedBeforeQuery"], d["rejectedBeforeQuery"], d["noCode"]) == (2, 1, 0)
    assert (d["count"], d["exhaustedAfterQuery"]) == (3, 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        test(Path(tmp), args.package.resolve())
    print("Verified LP exhaustion, ABI reverts and a subsequent authorized rename")
