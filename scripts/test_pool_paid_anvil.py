"""Compare paid ThreePool requests to mined Cancun transactions on pinned Anvil."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import time

from test_pool_scenario import EXAMPLE, FLAGS, THREE, hence
from test_three_pool_limits import ROOT, curve, hexcode, toolchain


def remap(data, addresses, prefix):
    """Only replace exact ABI address words in the fixture (preserve selectors)."""
    start = 2 + 2 * prefix
    assert (len(data) - start) % 64 == 0
    words = [data[i:i+64] for i in range(start, len(data), 64)]
    return data[:start] + "".join(addresses.get(w, w) for w in words)


def submit(node, timestamp, tx):
    node.rpc("evm_setNextBlockTimestamp", timestamp)
    digest = node.rpc("eth_sendTransaction", tx)
    for _ in range(200):
        receipt = node.rpc("eth_getTransactionReceipt", digest)
        if receipt:
            assert int(receipt["effectiveGasPrice"], 16) == int(tx["gasPrice"], 16)
            return digest, receipt
        time.sleep(.01)
    raise TimeoutError(digest)


def fees_for(limit, used, price):
    return dict(price=price, upfront=limit * price, returnedWei=(limit - used) * price, paidWei=used * price)


def deploy(node, package):
    source = json.loads(EXAMPLE.read_bytes())
    addresses = {curve.words(source["deployments"][0]["from"]): curve.words(node.sender)}
    images, gas, sites = {}, [], {}
    fees, transactions = [], []
    prices = (1_000_000_001, 2_100_000_003, 4_700_000_007, 3_500_000_033, 7_000_000_011)
    for row, price in zip(source["deployments"], prices, strict=True):
        role = row["role"]
        base = "token" if role.startswith("coin") else "curve_lp" if role == "lp" else ""
        init = hexcode(ROOT / "backend" / f"{base}.creation.hex" if base else package / "creation.hex")
        runtime = hexcode(package / (base + ".runtime.hex" if base else "runtime.hex"))
        args = remap(row["input"], addresses, 0)
        tx = {"from": node.sender, "gas": hex(row["gasLimit"]), "gasPrice": hex(price),
              "data": "0x" + init.hex() + args[2:]}
        transactions.append(tx)
        before = balances(node, [node.sender])
        digest, receipt = submit(node, row["timestamp"], tx)
        mined = node.rpc("eth_getTransactionByHash", digest)
        assert int(mined["gas"], 16) == row["gasLimit"] and mined["input"] == tx["data"]
        assert receipt["status"] == "0x1"
        addr = receipt["contractAddress"]
        assert node.rpc("eth_getCode", addr, "latest") == "0x" + runtime.hex()
        images[role] = dict(address=addr, init=sha256(init).hexdigest(), runtime=sha256(runtime).hexdigest())
        gas.append(int(receipt["gasUsed"], 16))
        fees.append(fees_for(row["gasLimit"], gas[-1], price))
        assert balances(node, [node.sender])[node.sender] == before[node.sender] - fees[-1]["paidWei"]
        addresses[curve.words(row["to"])] = curve.words(addr)
        sites[row["to"]] = addr
        row.update({"from": node.sender, "to": addr, "input": args, "gasPrice": price})
    rows = source["requests"]
    for r in rows:
        r.update({"from": node.sender, "to": sites[r["to"]], "input": remap(r["input"], addresses, 4)})
    source["balances"] = balances(node, [node.sender, *sites.values()], "0x0")
    source["requests"] = requests(rows, source["deployments"][-1]["timestamp"])
    deployed = balances(node, source["balances"])
    assert source["balances"][node.sender] - deployed[node.sender] == sum(f["paidWei"] for f in fees)
    return source, transactions, dict(images=images, deployGas=gas, deployFees=fees, afterDeployment=deployed)


def requests(rows, start):
    warm = dict(address=rows[6]["to"], storageKeys=[curve.hexword(1)])  # LP totalSupply
    calls = []

    def add(index, price, **overrides):
        row = dict(rows[index], timestamp=start + len(calls) + 1, gasPrice=price, **overrides)
        assert row["keep"]
        calls.append(row)

    # The first transfer spends its entire finite allowance. The second
    # token has no approval yet, so the pool must undo that transfer.
    account, pool = rows[1]["from"], rows[4]["to"]
    balance = "0x70a08231" + curve.words(account)
    allowance = "0xdd62ed3e" + curve.words(account) + curve.words(pool)

    def observe_coin0():
        add(1, 3, input=allowance)
        add(1, 3, input=balance)

    add(0, 2)  # set_minter
    add(1, 3, input=rows[1]["input"][:-64] + rows[4]["input"][10:74])
    add(3, 5)
    observe_coin0()
    add(4, 6)  # rejected after coin0 transferred
    observe_coin0()
    add(2, 4)
    add(4, 6)  # retry identical calldata
    observe_coin0()
    add(1, 3)  # restore unlimited allowance for the swap and clear tests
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


def balances(node, accounts, block="latest"):
    return {a: int(node.rpc("eth_getBalance", a, block), 16) for a in accounts}


def frame_status(frame):
    error = frame.get("error", "").lower()
    return "returned" if not error else "reverted" if "revert" in error else "exception"


def effects(receipt, trace):
    """Take committed logs from the receipt and all attempted subcalls from the trace."""
    logs = [dict(address=log["address"].lower(), topics=[topic.lower() for topic in log["topics"]],
                 data=log["data"].lower()) for log in receipt["logs"]]
    children = []
    pending = list(reversed(trace.get("calls", [])))
    while pending:
        child = pending.pop()
        assert child["type"] in ("CALL", "STATICCALL"), child
        children.append(dict(kind=child["type"], sender=child["from"].lower(), target=child["to"].lower(),
                             value=int(child.get("value", "0x0"), 16), input=child["input"].lower(),
                             status=frame_status(child), output=child.get("output", "0x").lower()))
        pending.extend(reversed(child.get("calls", [])))
    return dict(logs=logs, children=children)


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
    digest, receipt = submit(node, row["timestamp"], tx)
    mined = node.rpc("eth_getTransactionByHash", digest)
    trace = node.rpc("debug_traceTransaction", digest, {"tracer": "callTracer"})
    assert int(mined["gas"], 16) == limit and int(trace["gas"], 16) == row["frameGas"]
    assert mined.get("accessList", []) == row.get("accessList", [])
    assert int(mined["value"], 16) == value
    status = frame_status(trace)
    assert int(receipt["status"], 16) == (status == "returned")
    used = int(receipt["gasUsed"], 16)
    details = effects(receipt, trace)
    call = dict(status=status, output=trace.get("output", "0x"), gasUsed=used, keep=True,
                children=len(details["children"]), logs=len(details["logs"]))
    return call, details, fees_for(limit, used, price), digest


def insufficient(attempt):
    try:
        attempt()
    except RuntimeError as exc:
        assert "insufficient funds for gas * price + value" in str(exc).lower(), exc
    else:
        raise AssertionError("Anvil admitted an unfunded transaction")


def check_deploy_limit(node, source, transactions, measured):
    # The first two CREATEs commit. A check based on the initial balance
    # or on actual gas used would wrongly let the third one through.
    fees = measured["deployFees"]
    needed = fees[2]["upfront"] - 1
    opening = needed + fees[0]["paidWei"] + fees[1]["paidWei"]
    node.rpc("anvil_setBalance", node.sender, hex(opening))
    for tx, row in zip(transactions[:2], source["deployments"][:2], strict=True):
        _, receipt = submit(node, row["timestamp"], tx)
        assert receipt["status"] == "0x1" and receipt["contractAddress"] == row["to"]
    third = source["deployments"][2]
    assert balances(node, [node.sender])[node.sender] == needed
    insufficient(lambda: submit(node, third["timestamp"], transactions[2]))
    assert node.rpc("eth_getCode", third["to"], "latest") == "0x"
    assert balances(node, [node.sender])[node.sender] == needed
    measured["rejectedOpening"] = opening


def check_liquidity(source, calls, receipts):
    rows = source["requests"]
    assert rows[5]["input"] == rows[9]["input"]
    amount = int(rows[5]["input"][10:74], 16)
    second = int(rows[5]["input"][74:138], 16)
    pool = rows[5]["to"]
    assert calls[5]["status"] == "reverted" and calls[5]["output"] == "0x"
    assert receipts[5]["logs"] == []
    supply, first, denied = receipts[5]["children"]
    assert supply["kind"] == "STATICCALL" and supply["status"] == "returned"
    assert first["input"].startswith("0x23b872dd") and first["target"] == rows[1]["to"]
    assert first["status"] == "returned" and first["output"] == curve.hexword(1)
    assert denied["input"].startswith("0x23b872dd") and denied["target"] == rows[8]["to"]
    assert denied["status"] == "reverted"
    # ERC20InsufficientAllowance(pool, 0, second) survives only in the child.
    assert denied["output"] == "0xfb8f41b2" + curve.words(pool) + curve.words(0) + curve.words(second)
    assert calls[9]["status"] == "returned" and len(receipts[9]["logs"]) == 5
    assert receipts[9]["children"][1] == first

    def holdings(index):
        allowance, balance = calls[index:index + 2]
        assert allowance["status"] == balance["status"] == "returned"
        return int(allowance["output"], 16), int(balance["output"], 16)

    assert holdings(3) == holdings(6) == (amount, 10**24)
    assert holdings(10) == (0, 10**24 - amount)


def measure(node, package):
    node.rpc("anvil_setBalance", node.sender, hex(10**18))
    snapshot = node.rpc("evm_snapshot")
    source, transactions, measured = deploy(node, package)
    calls, receipts, fees = [], [], []
    last = measured["afterDeployment"]
    for index, row in enumerate(source["requests"]):
        call, receipt, charge, digest = mine(node, row)
        current = balances(node, last)
        # Successful calls carry no ETH. All nonzero attempts must roll back
        # the credit on every contract, including on exceptional termination.
        paid = last[node.sender] - current[node.sender]
        assert current == last | {node.sender: last[node.sender] - charge["paidWei"]}, index
        assert charge["upfront"] - paid == charge["returnedWei"]
        if row.get("value"):
            assert call["status"] == ("reverted" if row["frameGas"] else "exception")
            assert call["logs"] == call["children"] == 0 and call["output"] == "0x"
        clear = row["input"].startswith("0x095ea7b3") and row["input"].endswith(curve.words(0))
        if clear or row["input"].startswith("0x4515cef3") and not row.get("value"):
            # Clearing allowance earns 4800 in the trace. REVERT cancels this
            # credit even when transferFrom itself returned successfully.
            stop = node.rpc("debug_traceTransaction", digest, {})["structLogs"][-1]
            assert stop["op"] in ("REVERT", "RETURN", "STOP") and stop["refund"] == 4800
            credit = 0 if call["status"] == "reverted" else stop["refund"]
            assert (stop["gas"] + credit) * charge["price"] == charge["returnedWei"]
        last = current
        calls.append(call)
        receipts.append(receipt)
        fees.append(charge)
    check_liquidity(source, calls, receipts)
    warm = next(i for i, row in enumerate(source["requests"]) if "accessList" in row)
    assert calls[warm]["gasUsed"] - calls[warm - 1]["gasUsed"] == 4300 - 2000
    assert calls[warm + 1]["gasUsed"] - calls[warm]["gasUsed"] == 4300
    before, rejected, restored, swapped, after = calls[warm + 2:warm + 7]
    assert rejected["status"] == "reverted" and before["output"] == restored["output"]
    # The reverted swap erases the token log, but its successful transferFrom is still in the trace.
    undo = receipts[warm + 3]
    assert undo["logs"] == [] and len(undo["children"]) == 1
    assert undo["children"][0]["status"] == "returned"
    assert undo["children"][0]["input"].startswith("0x23b872dd")
    assert swapped["status"] == "returned"
    assert int(after["output"], 16) - int(restored["output"], 16) == 999599
    assert fees[-1]["returnedWei"] == 0

    # The same priced request is admissible without value. Adding value
    # exceeding post-settlement funds by one wei must fail before execution.
    short = dict(source["requests"][warm], timestamp=source["requests"][-1]["timestamp"] + 1,
                 value=last[node.sender] - fees[warm]["upfront"] + 1)
    insufficient(lambda: mine(node, short))
    assert balances(node, last) == last
    assert node.rpc("evm_revert", snapshot)
    check_deploy_limit(node, source, transactions, measured)
    return source, short, dict(measured, calls=calls, receipts=receipts, fees=fees, final=last)


def check(work, package, source, short, measured):
    path = work / "scenario.json"
    path.write_text(json.dumps(source))
    options = ("verify", THREE, package, *FLAGS, path)
    report = hence(work, *options)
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
    assert execution["funding"]["afterDeployment"] == measured["afterDeployment"]
    assert execution["funding"]["final"] == measured["final"]
    for i, (proved, mined) in enumerate(zip(execution["calls"], measured["calls"], strict=True)):
        assert proved == mined, (i, proved, mined)
    for i, (proved, mined) in enumerate(zip(execution["receipts"], measured["receipts"], strict=True)):
        assert proved == mined, (i, proved, mined)
    bad = dict(source, requests=source["requests"] + [short])
    path.write_text(json.dumps(bad))
    hence(work, *options, reject=f"Unpayable request index {len(source['requests'])} (zero-based)")
    creator = source["deployments"][0]["from"]
    short_deploy = dict(source, balances=source["balances"] | {creator: measured["rejectedOpening"]})
    path.write_text(json.dumps(short_deploy))
    hence(work, *options, reject="Unpayable deployment index 2 (zero-based)")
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
    deploy_cost = sum(c["paidWei"] for c in measured["deployFees"])
    costs = sum(c["paidWei"] for c in measured["fees"])
    print(f"ThreePool Cancun: 5 CREATE ({deploy_cost} wei), {len(measured['calls'])} CALL ({costs} wei), "
          "unfunded CREATE and CALL rejected")


if __name__ == "__main__":
    main()
