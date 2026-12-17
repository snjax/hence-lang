"""Compare paid ThreePool requests to mined Cancun transactions on pinned Anvil."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import time

from test_pool_scenario import EXAMPLE, FLAGS, THREE, fem
from test_three_pool_limits import ROOT, curve, hexcode, toolchain


def remap(data, addresses, prefix):
    """Only replace exact ABI address words in the fixture (preserve selectors)."""
    start = 2 + 2 * prefix
    assert (len(data) - start) % 64 == 0
    words = [data[i:i+64] for i in range(start, len(data), 64)]
    return data[:start] + "".join(addresses.get(w, w) for w in words)


def deploy(node, package):
    # CREATE has no modeled fee. Charge zero on chain, then use actual
    # post-CREATE balances as the available funds for the paid suffix.
    source = json.loads(EXAMPLE.read_bytes())
    addresses = {curve.words(source["deployments"][0]["from"]): curve.words(node.sender)}
    images, gas, sites = {}, [], {}
    for row in source["deployments"]:
        role = row["role"]
        base = "token" if role.startswith("coin") else "curve_lp" if role == "lp" else ""
        init = hexcode(ROOT / "backend" / f"{base}.creation.hex" if base else package / "creation.hex")
        runtime = hexcode(package / (base + ".runtime.hex" if base else "runtime.hex"))
        args = remap(row["input"], addresses, 0)
        receipt = node.tx(None, "0x" + init.hex() + args[2:], seconds=row["timestamp"] - node.timestamp)
        addr = receipt["contractAddress"]
        assert node.rpc("eth_getCode", addr, "latest") == "0x" + runtime.hex()
        assert int(receipt["effectiveGasPrice"], 16) == 0 and row["gasLimit"] == 12_000_000
        images[role] = dict(address=addr, init=sha256(init).hexdigest(), runtime=sha256(runtime).hexdigest())
        gas.append(int(receipt["gasUsed"], 16))
        addresses[curve.words(row["to"])] = curve.words(addr)
        sites[row["to"]] = addr
        row.update({"from": node.sender, "to": addr, "input": args})
    rows = source["requests"]
    for r in rows:
        r.update({"from": node.sender, "to": sites[r["to"]], "input": remap(r["input"], addresses, 4)})
    source["balances"] = balances(node, [node.sender, *sites.values()])
    source["requests"] = requests(rows, node.timestamp)
    return source, images, gas


def requests(rows, start):
    warm = dict(address=rows[6]["to"], storageKeys=[curve.hexword(1)])  # LP totalSupply
    calls = []

    def add(index, price, **overrides):
        row = dict(rows[index], timestamp=start + len(calls) + 1, gasPrice=price, **overrides)
        assert row["keep"]
        calls.append(row)

    for i in range(5):  # set_minter, approvals, add_liquidity
        add(i, i + 2)
    add(6, 5)
    add(6, 5, accessList=[warm])
    add(6, 5, accessList=[warm, warm])
    for i in [8, 11, 12, 13, 14]:  # before, slippage revert, after, successful swap, after
        add(i, 7)
    add(1, 11, input=rows[1]["input"][:-64] + curve.words(0))  # clear a nonzero allowance
    for i in (0, 1, 4):  # nonpayable LP, token and pool
        add(i, 13, value=123)
    add(6, 17, value=9, frameGas=0)
    return calls


def balances(node, accounts):
    return {a: int(node.rpc("eth_getBalance", a, "latest"), 16) for a in accounts}


def mine(node, row):
    # Compute the envelope independently of the compiler's gas_meter.
    raw = bytes.fromhex(row["input"][2:])
    intrinsic = 21_000 + sum(16 if b else 4 for b in raw)
    intrinsic += sum(2400 + 1900 * len(e["storageKeys"]) for e in row.get("accessList", []))
    limit = row["frameGas"] + intrinsic
    value, price = row.get("value", 0), row["gasPrice"]
    tx = {"from": row["from"], "to": row["to"], "data": row["input"],
          "gas": hex(limit), "value": hex(value), "gasPrice": hex(price)}
    if "accessList" in row:
        tx["accessList"] = row["accessList"]
    node.rpc("evm_setNextBlockTimestamp", row["timestamp"])
    digest = node.rpc("eth_sendTransaction", tx)
    for _ in range(200):
        receipt = node.rpc("eth_getTransactionReceipt", digest)
        if receipt:
            break
        time.sleep(.01)
    else:
        raise TimeoutError(digest)
    mined = node.rpc("eth_getTransactionByHash", digest)
    trace = node.rpc("debug_traceTransaction", digest, {"tracer": "callTracer"})
    assert int(mined["gas"], 16) == limit and int(trace["gas"], 16) == row["frameGas"]
    assert mined.get("accessList", []) == row.get("accessList", [])
    assert int(receipt["effectiveGasPrice"], 16) == price and int(mined["value"], 16) == value
    error = trace.get("error", "").lower()
    status = "returned" if not error else "reverted" if "revert" in error else "exception"
    assert int(receipt["status"], 16) == (status == "returned")
    used = int(receipt["gasUsed"], 16)
    call = dict(status=status, output=trace.get("output", "0x"), gasUsed=used, keep=True,
                children=len(trace.get("calls", [])), logs=len(receipt["logs"]))
    refund = (limit - used) * price
    return call, dict(price=price, upfront=limit * price, returnedWei=refund, paidWei=used * price), digest


def measure(node, package):
    node.rpc("anvil_setBalance", node.sender, hex(10**18))
    source, images, deploy_gas = deploy(node, package)
    calls, fees = [], []
    last = source["balances"]
    for index, row in enumerate(source["requests"]):
        call, charge, digest = mine(node, row)
        current = balances(node, last)
        # Successful calls carry no ETH. All nonzero attempts must roll back
        # the credit on every contract, including on exceptional termination.
        paid = last[node.sender] - current[node.sender]
        assert current == last | {node.sender: last[node.sender] - charge["paidWei"]}, index
        assert charge["upfront"] - paid == charge["returnedWei"]
        if row.get("value"):
            assert call["status"] == ("reverted" if row["frameGas"] else "exception")
            assert call["logs"] == call["children"] == 0 and call["output"] == "0x"
        if index == 13:
            # Distinguish EVM SSTORE refund from unspent transaction gas.
            stop = node.rpc("debug_traceTransaction", digest, {})["structLogs"][-1]
            assert stop["op"] == "RETURN" and stop["refund"] == 4800
            assert (stop["gas"] + stop["refund"]) * charge["price"] == charge["returnedWei"]
        last = current
        calls.append(call)
        fees.append(charge)
    assert calls[6]["gasUsed"] - calls[5]["gasUsed"] == 4300 - 2000
    assert calls[7]["gasUsed"] - calls[6]["gasUsed"] == 4300
    assert calls[9]["status"] == "reverted" and calls[8]["output"] == calls[10]["output"]
    assert int(calls[12]["output"], 16) - int(calls[10]["output"], 16) == 999599
    assert fees[-1]["returnedWei"] == 0

    # The same priced request is admissible without value. Adding value
    # exceeding post-settlement funds by one wei must fail before execution.
    short = dict(source["requests"][6], timestamp=source["requests"][-1]["timestamp"] + 1,
                 value=last[node.sender] - fees[6]["upfront"] + 1)
    try:
        mine(node, short)
    except RuntimeError as exc:
        assert "insufficient funds for gas * price + value" in str(exc).lower(), exc
    else:
        raise AssertionError("Anvil admitted an unfunded CALL")
    assert balances(node, last) == last
    return source, short, dict(images=images, deployGas=deploy_gas, calls=calls, fees=fees, final=last)


def check(work, package, source, short, measured):
    path = work / "scenario.json"
    path.write_text(json.dumps(source))
    options = ("verify", THREE, package, *FLAGS, path)
    report = fem(work, *options)
    scenario = report["scenario"]
    assert report["sha256"] == {p.name: sha256(p.read_bytes()).hexdigest() for p in package.iterdir()}
    assert scenario["sha256"] == sha256(path.read_bytes()).hexdigest()
    assert scenario["certificateSHA256"] == report["trust"]["sourceProofSHA256"]
    images = measured["images"]
    assert scenario["addresses"] == {k: v["address"] for k, v in images.items()}
    assert report["runtimeSHA256"] == dict(lp=images["lp"]["runtime"],
                                           coins=[images[f"coin{i}"]["runtime"] for i in range(3)])
    execution = scenario["journals"]["inputs"]["execution"]
    assert execution["deployGas"] == measured["deployGas"]
    assert execution["funding"]["initial"] == source["balances"]
    assert execution["funding"]["final"] == measured["final"]
    for i, (proved, mined) in enumerate(zip(execution["calls"], measured["calls"], strict=True)):
        assert proved == mined, (i, proved, mined)
    bad = dict(source, requests=source["requests"] + [short])
    path.write_text(json.dumps(bad))
    fem(work, *options, reject=f"Unpayable request index {len(source['requests'])} (zero-based)")
    return dict(certificateSHA256=scenario["certificateSHA256"], requests=source,
                anvil=measured, lean=execution)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True, type=Path, help="verified three-pool-linked package")
    parser.add_argument("--report", type=Path, help="save evidence for both executions")
    args = parser.parse_args()
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with curve.anvil("--base-fee", "0", "--gas-price", "0", "--steps-tracing") as node:
        source, short, measured = measure(node, args.package)
    with TemporaryDirectory() as folder:
        evidence = check(Path(folder), args.package.resolve(), source, short, measured)
    if args.report:
        args.report.write_text(json.dumps(evidence, indent=2) + "\n")
    costs = sum(c["paidWei"] for c in measured["fees"])
    print(f"ThreePool Cancun: 5 CREATE, {len(measured['calls'])} paid calls, {costs} wei, unfunded call rejected")


if __name__ == "__main__":
    main()
