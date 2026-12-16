"""Run every exported ThreePool selector on the pinned Cancun Anvil at its exact limit.

The baseline has identical transactions, timestamps and calldata with a high
budget. This is an independent execution check, not a source of gas bounds.
"""
import hashlib
import json
import os
from pathlib import Path
import sys
import time

from gas_meter import intrinsic

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "experiment/curve"), str(ROOT / "bench")]
import bench as curve
import toolchain


def hexcode(path):
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def run(node, report, folder, limited):
    def code(role, prefix, kind):
        path = folder / f"{kind}.hex" if role == "client" else ROOT / "backend" / f"{prefix}.{kind}.hex"
        return hexcode(path)

    def deploy(role, prefix, args=""):
        init, runtime = (code(role, prefix, k) for k in ("creation", "runtime"))
        assert report["images"][role] == {"bytes": len(runtime), "sha256": hashlib.sha256(runtime).hexdigest()}
        receipt = node.tx(None, "0x" + init.hex() + args)
        addr = receipt["contractAddress"]
        assert node.rpc("eth_getCode", addr, "latest") == "0x" + runtime.hex()
        return addr

    coins = [deploy("coin", "token") for _ in range(3)]
    lp = deploy("lp", "curve_lp")
    pool = deploy("client", None, curve.words(node.sender, *coins, lp, curve.A, curve.FEE, curve.ADMIN_FEE))
    node.tx(lp, curve.data("set_minter(address)", pool))
    for coin in coins:
        node.tx(coin, curve.data("approve(address,uint256)", pool, curve.MAX))

    rows = {m["signature"]: m for m in report["methods"]}
    assert len(rows) == len(report["methods"]) == 38
    outputs = {}
    completed = set()

    def invoke(key, sig, data, timestamp, success):
        row = rows[sig]
        assert row["status"] == "conditional" and row["selector"] == data[:10] == curve.data(sig)
        assert timestamp > node.timestamp
        node.timestamp = timestamp
        node.rpc("evm_setNextBlockTimestamp", timestamp)
        limit = row["frame"] if limited else 12_000_000
        gas = intrinsic(bytes.fromhex(data[2:])) + limit
        digest = node.rpc("eth_sendTransaction", {"from": node.sender, "to": pool, "data": data, "gas": hex(gas)})
        for _ in range(200):
            receipt = node.rpc("eth_getTransactionReceipt", digest)
            if receipt:
                break
            time.sleep(0.01)
        else:
            raise TimeoutError(digest)
        trace = node.rpc("debug_traceTransaction", digest, {"tracer": "callTracer"})
        assert int(trace["gas"], 16) == limit, (key, limit, trace["gas"])
        assert (receipt["status"] == "0x1") == success, (key, limit, trace.get("error"))
        assert ("error" not in trace) == success, (key, trace.get("error"))
        if success:
            completed.add(sig)
        else:
            assert "revert" in trace["error"].lower(), (key, trace["error"])
        logs = [(e["address"], e["topics"], e["data"]) for e in receipt["logs"]]
        roots = [node.rpc("eth_getProof", a, [], "latest")["storageHash"] for a in [pool, *coins, lp]]
        outputs[key] = (curve.normalized(trace), logs, roots)

    steps = json.loads((ROOT / "experiment/curve/observations.json").read_bytes())
    for name, step in steps.items():
        sig, trace = step["signature"], step["trace"]
        assert trace["to"] == pool and trace["from"] == node.sender
        data = trace["input"]
        if name == "initial_add":
            # Keep some of the fixed supply for the subsequent 0 -> 1 exchange.
            data = curve.data(sig, *(500_000 * u for u in curve.UNIT), 0)
        invoke(name, sig, data, step["timestamp"], step["success"])
    for sig in sorted(set(rows) - completed):
        assert rows[sig]["view"] and sig.endswith(("()", "(uint256)"))
        for i in range(1 if sig.endswith("()") else 3):
            args = [] if sig.endswith("()") else [i]
            invoke((sig, i), sig, curve.data(sig, *args), node.timestamp + 10, True)
    assert completed == set(rows)
    return outputs


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    report = json.loads((ROOT / ".work/ThreePoolGas/report.json").read_bytes())
    with curve.anvil() as node:
        curve.keccak256 = lambda b: bytes.fromhex(node.rpc("web3_sha3", "0x" + b.hex())[2:])
        base = node.rpc("evm_snapshot")
        baseline = run(node, report, ROOT / ".work/ThreePool", False)
        assert node.rpc("evm_revert", base)
        node.timestamp = curve.T0
        bounded = run(node, report, ROOT / ".work/ThreePool", True)
        assert baseline.keys() == bounded.keys()
        for key in baseline:
            assert baseline[key] == bounded[key], key
    print(f"ThreePool Cancun: 38 methods, {len(bounded)} transactions per replay, matching traces, logs and storage")


if __name__ == "__main__":
    main()
