"""Check LP set_name at the gas limits for entering and completing owner().

    python3 -B scripts/test_three_pool_child_gas.py .work/BareThreePool02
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
from test_three_pool_exhaustion import frame_gas
from test_three_pool_limits import curve, toolchain
from test_three_pool_queries import rename
from anvil_history import record


def history(package):
    handoff, name = "0x1652e9fc", "0x06fdde03"
    change = rename(b"right", b"R")
    methods = {handoff: "set_minter", name: "name", change[:10]: "set_name"}
    # LP frame gas -> gas forwarded to the cold pool. None means no child.
    # Even at 7380 the EIP-150 reserve is only 36. The parent needs 40
    # through JUMPI alone, so an exhausted owner() leaves no path to REVERT.
    limits = {5020: None, 5021: 0, 7000: 1949, 7380: 2323, 7381: 2324}
    with curve.anvil("--steps-tracing") as node:
        codes, lp, pool = deploy_pool(node, package)
        node.tx(lp, handoff + curve.words(pool))
        node.tx(lp, name)
        before = node.rpc("eth_getProof", lp, [], "latest")["storageHash"]
        for limit in limits:
            node.timestamp += 10
            node.rpc("evm_setNextBlockTimestamp", node.timestamp)
            gas = intrinsic(bytes.fromhex(change[2:])) + limit
            h = node.rpc("eth_sendTransaction", {"from": node.sender, "to": lp, "data": change, "gas": hex(gas)})
            for _ in range(200):
                if node.rpc("eth_getTransactionReceipt", h):
                    break
                sleep(0.01)
            else:
                raise TimeoutError(h)
            assert node.rpc("eth_getProof", lp, [], "latest")["storageHash"] == before
            if limit in (7380, 7381):
                steps = node.rpc("debug_traceTransaction", h, {"disableStorage": True})["structLogs"]
                last = steps[-1]
                assert (last["depth"], last["op"], last["gas"]) == (1, "JUMPI", 6)
        node.tx(lp, name)
        node.tx(lp, change)
        node.tx(lp, name)
        rows, gas = record(node.rpc, tuple(codes), codes, methods, accounts=(lp, pool))

    calls = rows[len(codes):]
    assert calls[1]["output"] == calls[-3]["output"] != calls[-1]["output"]
    assert calls[-1]["output"] == "0x" + curve.words(32, 5) + b"right".hex().ljust(64, "0")
    for i, (limit, forwarded) in enumerate(limits.items(), 2):
        t = calls[i]
        assert frame_gas(t) == limit and t["input"] == change
        assert t["error"] == "out of gas" and t["output"] == "0x" and not t["logs"]
        assert gas[len(codes)+i] == t["gasLimit"]
        if forwarded is None:
            assert not t["children"]
        else:
            child, = t["children"]
            assert child["gas"] == child["gasUsed"] == forwarded
            assert child["error"] == ("out of gas" if forwarded < 2324 else None)
    assert len(calls[-2]["children"]) == 1
    for t in calls:
        if not t["children"]:
            continue
        assert t["input"] == change
        child, = t["children"]
        assert (child["type"], child["from"], child["to"], child["input"]) == ("STATICCALL", lp, pool, "0x8da5cb5b")
        assert not t["ok"] or child["error"] is None
        assert child["output"] == ("0x" if child["error"] else "0x"+curve.words(node.sender))
        assert child["gasUsed"] == min(2324, child["gas"])
    return rows[:len(codes)], calls, gas


def test(work, package):
    deployments, calls, gas = history(package)
    creates = [{k: t[k] for k in ("role", "from", "to", "input", "gasLimit", "timestamp")}
               for t in deployments]
    # Discard the zero-gas child attempt. Its query still belongs in the counts.
    requests = [{k: t[k] for k in ("from", "to", "input", "timestamp")} |
                dict(frameGas=frame_gas(t), keep=frame_gas(t) != 5021) for t in calls]
    path = work / "inputs.json"
    path.write_text(json.dumps(dict(deployments=creates, requests=requests)))
    delivery = hence(work, "verify", THREE, package, "--engine", "three-pool-linked", "--trust", "native",
                   "--requests", path)
    scenario = delivery["scenario"]
    assert scenario["certificateSHA256"] == delivery["trust"]["sourceProofSHA256"]
    report = scenario["journals"]["inputs"]
    assert report["sha256"] == sha256(path.read_bytes()).hexdigest()
    assert report["execution"]["deployGas"] == gas[:len(creates)]
    assert report["execution"]["calls"] == [
        dict(status="returned" if t["ok"] else "exception", output=t["output"], keep=r["keep"],
             children=len(t["children"]), logs=len(t["logs"]), gasUsed=cost)
        for t, r, cost in zip(calls, requests, gas[len(creates):], strict=True)]
    lp = report["lp"]
    assert lp["combined"]["covered"] and lp["setName"] == 6 and lp["malformed"] == 0
    d = lp["dialogues"]
    assert d["theorem"] == "JournalReplay.Dialogues" and d["includesDiscarded"]
    assert (d["exhaustedBeforeQuery"], d["rejectedBeforeQuery"], d["noCode"]) == (1, 0, 0)
    assert (d["count"], d["exhaustedInQuery"], d["exhaustedAfterQuery"]) == (5, 3, 4)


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
    print("Verified LP and pool gas exhaustion across both owner() boundaries")
