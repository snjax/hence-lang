"""Check rollback of successful child token payouts on Cancun Anvil and in the requests CLI.

    python3 -B scripts/test_three_pool_payout_gas.py .work/BareThreePool02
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
from anvil_history import record


def history(package):
    # Root frame budget, child count, root error, final child's error.
    oog = "out of gas"
    probes = [(25000, 2, oog, None), (30000, 3, oog, oog), (40000, 4, "execution reverted", oog),
              (40852, 4, oog, None), (40853, 4, None, None)]
    with curve.anvil("--steps-tracing") as node:
        codes, lp, pool = deploy_pool(node, package)

        def data(sig, *args):
            return node.rpc("web3_sha3", "0x" + sig.encode().hex())[:10] + curve.words(*args)

        coins = ["0x" + node.call(pool, data("coins(uint256)", i))[-40:] for i in range(3)]
        transfer = "transfer(address,uint256)"
        give = data(transfer, pool, 7)
        receive = data(transfer, node.sender, 7)
        payout = data("withdraw_admin_fees()")
        balance = data("balanceOf(address)", pool)
        methods = {give[:10]: "transfer", payout: "withdraw_admin_fees", balance[:10]: "balanceOf"}

        def roots():
            return [node.rpc("eth_getProof", addr, [], "latest")["storageHash"]
                    for addr in [*coins, pool, lp]]

        initial = roots()
        owner_balance = data("balanceOf(address)", node.sender)
        supply = int(node.call(coins[0], owner_balance), 16)
        node.tx(coins[0], give)
        before = roots()
        assert initial[0] != before[0] and initial[1:] == before[1:]
        for limit, _, error, _ in probes:
            node.timestamp += 10
            node.rpc("evm_setNextBlockTimestamp", node.timestamp)
            gas = intrinsic(bytes.fromhex(payout[2:])) + limit
            h = node.rpc("eth_sendTransaction", {"from": node.sender, "to": pool, "data": payout, "gas": hex(gas)})
            for _ in range(200):
                if node.rpc("eth_getTransactionReceipt", h):
                    break
                sleep(0.01)
            else:
                raise TimeoutError(h)
            steps = node.rpc("debug_traceTransaction", h, {"disableStorage": True})["structLogs"]
            events = [(s["depth"], s["op"]) for s in steps if s["op"] in ("SSTORE", "LOG3")]
            assert events == [(2, "SSTORE"), (2, "SSTORE"), (2, "LOG3")]
            last = {25000: ("SLOAD", 620), 30000: ("JUMPI", 7), 40000: ("REVERT", 4),
                    40852: ("TSTORE", 99), 40853: ("STOP", 0)}
            assert steps[-1]["depth"] == 1 and (steps[-1]["op"], steps[-1]["gas"]) == last[limit]
            if error:
                assert roots() == before
            assert int(node.call(coins[0], owner_balance), 16) == (supply - 7 if error else supply)
            node.tx(coins[0], balance)
        rows, costs = record(node.rpc, tuple(codes), codes, methods, accounts=(pool, *coins))
    calls = rows[len(codes):]
    assert calls[0]["ok"] and calls[0]["input"] == give
    for probe, t, read in zip(probes, calls[1::2], calls[2::2], strict=True):
        limit, count, error, child_error = probe
        assert (frame_gas(t), t["error"], t["output"]) == (limit, error, "0x")
        assert len(t["logs"]) == int(error is None)
        assert read["ok"] and read["input"] == balance
        assert read["output"] == curve.hexword(7 if error else 0)
        assert len(t["children"]) == count
        for i, c in enumerate(t["children"]):
            target = coins[max(0, i - 1)]
            value = [7, 1, 0, 0][i]
            expected = child_error if i == count - 1 else None
            assert (c["from"], c["to"], c["error"]) == (pool, target, expected)
            assert (c["type"], c["input"]) == (("CALL", receive) if i == 1 else ("STATICCALL", balance))
            assert c["output"] == ("0x" if expected else curve.hexword(value))
            if expected:
                assert c["gas"] == c["gasUsed"]
    return rows[:len(codes)], calls, costs


def test(work, package):
    deployments, calls, gas = history(package)
    creates = [{k: t[k] for k in ("role", "from", "to", "input", "gasLimit", "timestamp")}
               for t in deployments]
    # Discard the second OOG at the journal boundary. Its temporary transfer
    # and failed balanceOf must still be audited and included in the report.
    requests = [{k: t[k] for k in ("from", "to", "input", "timestamp")} |
                dict(frameGas=frame_gas(t), keep=frame_gas(t) != 30000) for t in calls]
    path = work / "inputs.json"
    path.write_text(json.dumps(dict(deployments=creates, requests=requests)))
    delivery = hence(work, "verify", THREE, package, "--engine", "three-pool-linked", "--trust", "native",
                   "--requests", path)
    scenario = delivery["scenario"]
    assert scenario["certificateSHA256"] == delivery["trust"]["sourceProofSHA256"]
    report = scenario["journals"]["inputs"]
    assert report["models"] == ["ThreePool", "CurveLP", "Token"]
    assert report["tokenInstances"] == ["coin0", "coin1", "coin2"]
    assert report["sha256"] == sha256(path.read_bytes()).hexdigest()
    status = {None: "returned", "out of gas": "exception", "execution reverted": "reverted"}
    assert report["execution"]["deployGas"] == gas[:len(creates)]
    assert report["execution"]["calls"] == [
        dict(status=status[t["error"]], output=t["output"], keep=r["keep"],
             children=len(t["children"]), logs=len(t["logs"]), gasUsed=cost)
        for t, r, cost in zip(calls, requests, gas[len(creates):], strict=True)]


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
    print("Verified ThreePool payout rollback across parent and child gas exhaustion")
