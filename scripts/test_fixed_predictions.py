"""Check independent or sequential Fixed forecasts against certified token calls."""
import argparse
from contextlib import nullcontext
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from fixed_prediction_inputs import render
from gas_meter import intrinsic
from test_fixed_constructor_cli import FIXED, ROOT, hence

CLIENT, CREATOR, TRADER, X, Y = 300, 100, 400, 200, 201
BALANCE = "balanceOf(address)"
PULL = "transferFrom(address,address,uint256)"
SEND = "transfer(address,uint256)"


def request(selector, *words, sender=TRADER):
    return dict(sender=sender, data=selector + "".join(f"{word:064x}" for word in words))


def collection(*, allowance=100, addresses=(CLIENT, CREATOR, TRADER, X)):
    client, owner, trader, x = addresses
    token = dict(address=x, creator=owner,
                 transfers=[dict(to=client, amount=7), dict(to=trader, amount=100)],
                 approvals=[dict(owner=trader, spender=client, amount=allowance)])
    # Each call starts from the constructor and the same initial book. Replaying
    # as a series would return 107 instead of 7 and exhaust the allowance.
    balance = request("0xb69ef8a8", sender=trader)
    collect = request("0xce3f865f", 100, sender=trader)
    return dict(client=client, creator=owner, args=[x], certifiedTokens=[token],
                requests=[balance, collect, dict(balance, timestamp=8), collect], timestamp=5)


def share_pool(*, minimum=181, addresses=(CLIENT, CREATOR, TRADER, X, Y)):
    client, owner, trader, x, y = addresses
    batch = collection(addresses=(client, owner, trader, x))
    batch["args"].append(y)
    batch["certifiedTokens"][0]["transfers"][0]["amount"] = 1000
    batch["certifiedTokens"].append(dict(address=y, creator=owner, transfers=[dict(to=client, amount=2000)]))
    # sellX must re-read 1100 after transferFrom. Reusing 1000 makes received = 0.
    batch["requests"] = [request("0x8f27d100", 100, sender=trader),
                         request("0x39d282cb", 100, minimum, sender=trader)]
    return batch


def encoded(batch):
    return json.dumps(batch).encode()


def parser_checks():
    batch = collection()
    rendered = render(encoded(batch))
    assert "def forecast : Calls.Forecast.Batch" in rendered
    assert "args := [200]" in rendered and "timestamp := 5" in rendered
    assert "data := [182, 158, 248, 168], timestamp := 8" in rendered
    assert "timestamp := 0" in rendered and "approvals := [(400, 300, 100)]" in rendered
    no_time = share_pool()
    del no_time["timestamp"]
    assert render(encoded(no_time)).count("timestamp := 0") == 3

    token, = batch["certifiedTokens"]
    call = batch["requests"][0]
    bad = [dict(batch, client=True), dict(batch, creator=-1), dict(batch, timestamp=2**256),
           dict(batch, args="1"), dict(batch, args=[2**256]), dict(batch, requests=[]),
           dict(batch, certifiedTokens=[]), dict(batch, certifiedTokens=[token, token]),
           dict(batch, storage={}), dict(batch, sequential=1)]
    bad.extend(dict(batch, requests=[dict(call, **patch)]) for patch in (
        dict(data="0x0"), dict(data="0x00\n#eval 3"), dict(data=[1]), dict(sender=2**160),
        dict(timestamp=True), dict(returns=[7]), dict(gas=1000)))
    bad.extend(dict(batch, certifiedTokens=[dict(token, **patch)]) for patch in (
        dict(materialize=False), dict(address=2**160), dict(creator="100"),
        dict(transfers=[dict(to=CLIENT, amount=-1)]),
        dict(approvals=[dict(owner=TRADER, spender=CLIENT, amount=2**256)])))
    duplicate = encoded(batch).replace(b'"sender":', b'"sender": 0, "sender":', 1)
    for raw in [duplicate, *map(encoded, bad)]:
        try:
            render(raw)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed input {raw}")


def deploy_assets(rpc, count):
    from allowance_fixture import hexfile
    from test_liquidity_market_evm import next_creation
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    owner, trader = rpc.call("eth_accounts")[:2]
    assets = []
    init = hexfile(ROOT / "backend/token.creation.hex")
    for _ in range(count):
        rc = rpc.send({"from": owner, "data": "0x"+init.hex(), "gas": hex(1_000_000)})
        token = rc["contractAddress"]
        assert rc["status"] == "0x1" and rpc.call("eth_getCode", token, "latest") == (
            "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex())
        assets.append(token)
    return tuple(int(addr, 16) for addr in (next_creation(rpc, owner), owner, trader, *assets))


def touched(steps, children):
    # Compare concrete SLOAD/SSTORE slots, independently of the DSL key encodings.
    targets = iter(int(c["to"], 16) for c in children)
    slots = set()
    for op in steps:
        if op["depth"] == 1 and op["op"] in ("STATICCALL", "CALL"):
            token = next(targets)
        if op["depth"] == 2 and op["op"] in ("SLOAD", "SSTORE"):
            slots.add((token, int(op["stack"][-1], 16)))
    return slots


def receipt_details(tx, steps, receipt, children):
    def octets(value):
        return list(bytes.fromhex(value[2:]))

    def child(c):
        assert c["type"] in ("CALL", "STATICCALL") and int(c.get("value", "0x0"), 16) == 0
        assert not c.get("error") and not c.get("calls")
        return dict(sender=int(c["from"], 16), target=int(c["to"], 16), static=c["type"] == "STATICCALL",
                    data=octets(c["input"]), output=octets(c.get("output", "0x")),
                    gas=int(c["gas"], 16), used=int(c["gasUsed"], 16))

    # The outer frame already pays for its children. The receipt includes the
    # transaction intrinsic and subtracts the capped refund.
    base = intrinsic(bytes.fromhex(tx["data"][2:]))
    frame = int(str(steps[0]["gas"]), 0)
    assert frame + base == int(tx["gas"], 16)
    left = int(str(steps[-1]["gas"]), 0) - int(str(steps[-1]["gasCost"]), 0)
    gross = base + frame - left
    used = int(receipt["gasUsed"], 16)
    assert 0 <= gross - used <= gross // 5
    logs = [dict(address=int(log["address"], 16), topics=[int(t, 16) for t in log["topics"]],
                 data=octets(log["data"])) for log in receipt["logs"]]
    return dict(intrinsic=base, gross=gross, refund=gross - used, used=used,
                children=list(map(child, children)), logs=logs)


def exercise(rpc, package, batch, result):
    from allowance_fixture import create, encode, hexfile
    from fixed_token_fixture import TRUE, check_call
    from run import isolated
    from test_fixed_funding import bound_transaction, check_trace

    def addr(n):
        return f"0x{n:040x}"

    def data(signature, *args):
        return rpc.keccak(signature.encode())[:10] + encode(args)

    rpc.call("evm_setNextBlockTimestamp", batch["timestamp"])
    init = hexfile(package / "creation.hex") + bytes.fromhex(encode(batch["args"]))
    client = create(rpc, addr(batch["creator"]), hexfile(package / "runtime.hex"), init, expected=result["deployment"])
    assert client == addr(batch["client"])
    assert int(rpc.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16) == batch["timestamp"]

    def send(sender, target, call):
        tx = {"from": addr(sender), "to": addr(target), "data": call, "gas": hex(200_000)}
        assert rpc.query(tx) == (True, TRUE) and rpc.send(tx)["status"] == "0x1"

    for token in batch["certifiedTokens"]:
        for row in token["transfers"]:
            send(token["creator"], token["address"], data(SEND, row["to"], row["amount"]))
        for row in token.get("approvals", []):
            send(row["owner"], token["address"], data("approve(address,uint256)", row["spender"], row["amount"]))

    assets = list(map(addr, batch["args"]))
    x = assets[0]
    trader = addr(batch["requests"][0]["sender"])

    def state(spent):
        reserve = 7 if len(assets) == 1 else 1000
        checks = [(x, data(BALANCE, client), reserve + spent), (x, data(BALANCE, trader), 100 - spent),
                  (x, data("allowance(address,address)", trader, client), 100 - spent)]
        if len(assets) == 1:
            checks.append((client, data("stored()"), spent))
        else:
            paid = 181 if spent else 0
            checks.extend([(assets[1], data(BALANCE, client), 2000 - paid), (assets[1], data(BALANCE, trader), paid)])
        rpc.check([("eth_call", [{"to": dst, "data": call}, "latest"], "0x" + encode([value]))
                   for dst, call, value in checks], "forecast balances, allowance and local state")

    sequential = batch.get("sequential", False)
    spent = 0
    for row, call in zip(batch["requests"], result["calls"], strict=True):
        frame, schedule = call["frame"], call["requests"]
        tx = bound_transaction(addr(row["sender"]), client, row["data"], frame)
        state(spent)
        with nullcontext() if sequential else isolated(rpc):
            steps = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})["structLogs"]
            logs = check_trace(rpc, call["signature"], tx, frame, len(schedule))
            rpc.call("evm_setNextBlockTimestamp", row["timestamp"])
            receipt = rpc.send(tx)
            assert receipt["status"] == "0x1" and len(receipt["logs"]) == logs
            block = rpc.call("eth_getBlockByHash", receipt["blockHash"], False)
            assert int(block["timestamp"], 16) == row["timestamp"]
            trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
            children = check_call(trace, "CALL", trader, client, row["data"], "0x" + encode(call["returns"]))
            assert [c["input"][:10] for c in children] == [data(sig) for sig in schedule]
            for key, actual in receipt_details(tx, steps, receipt, children).items():
                # Keep JSON booleans distinct from numeric 0/1.
                assert json.dumps(call[key], sort_keys=True) == json.dumps(actual, sort_keys=True), (
                    call["signature"], key, call[key], actual)
            observed = touched(steps, children)
            reported = {(cell["token"], cell["slot"]) for cell in call["cells"]}
            assert observed == reported, (observed, reported)
            if len(assets) == 2 and PULL in schedule:
                assert [c["output"] for c in children] == ["0x"+encode([n]) for n in (1000, 2000, 1, 1100, 1)]
            after = spent + (100 if PULL in schedule else 0)
            state(after)
            if sequential:
                spent = after
    state(spent)
    if sequential and len(assets) == 1:
        # The exact same collect was valid before the first debit. The new
        # transaction reverts without undoing earlier successful transactions.
        row, call = batch["requests"][1], result["calls"][1]
        tx = bound_transaction(trader, client, row["data"], call["frame"])
        rpc.call("evm_setNextBlockTimestamp", batch["requests"][-1]["timestamp"] + 1)
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x0" and not receipt["logs"]
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        child, = check_call(trace, "CALL", trader, client, row["data"], ok=False)
        error = data("ERC20InsufficientAllowance(address,uint256,uint256)", client, 0, 100)
        assert not check_call(child, "CALL", client, x, data(PULL, trader, client, 100), error, ok=False)
        state(spent)


def check_cli(work, name, batch, expected, negatives, rpc=None):
    source = ROOT / "examples/fixed" / (name + ".lean")
    path, package = work / (name + ".json"), work / name
    sequential = batch.get("sequential", False)

    def timed(inputs):
        if rpc is None and not sequential:
            return inputs
        start = 4_000_000_000 + 86400 * len(inputs["args"]) if rpc is not None else inputs["timestamp"]
        rows = [dict(row, timestamp=start + 100 + i) for i, row in enumerate(inputs["requests"])]
        return dict(inputs, timestamp=start, requests=rows)

    batch = timed(batch)
    path.write_bytes(encoded(batch))
    args = (source, package, *FIXED, "--trust", "native", "--gas", "--requests", path)

    def run(action):
        return json.loads(hence(action, *args).splitlines()[-1])["gas"]

    report = run("build")
    assert run("verify") == report
    result = report["token"]["requests"]
    if sequential:
        assert result["sequential"] is True
    else:
        assert "sequential" not in result
    assert result["sha256"] == sha256(path.read_bytes()).hexdigest() and result["scope"]
    assert type(result["deployment"]) is int and result["deployment"] > 53000
    trust = result["trust"]
    assert trust["policy"] == "native" and trust["theorem"] == "Hence.FixedGas.verifiedForecast"
    assert any(row["name"].startswith(trust["theorem"] + "._native.") for row in trust["additional"])
    methods = {row["signature"]: row for row in report["methods"]}
    for call, (signature, returned, requests) in zip(result["calls"], expected, strict=True):
        assert call["signature"] == signature and call["returns"] == returned
        assert call["requests"] == methods[signature]["requests"] == requests
        assert 0 < call["frame"] == methods[signature]["frame"]
    if rpc is not None:
        exercise(rpc, package, batch, result)
    for invalid, reason in negatives:
        path.write_bytes(encoded(timed(invalid)))
        error = hence("verify", *args, reject=reason)
        assert "FIXED_GAS " not in error and "HENCE_AXIOM " not in error, error
    mode = "sequential" if sequential else "independent"
    print(f"{name} checked {len(expected)} {mode} predictions and {len(negatives)} refusals")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    parser.add_argument("--sequential", action="store_true", help="carry state across requests in each batch")
    modes.add_argument("--anvil", action="store_true", help="check actual transactions on Cancun")
    modes.add_argument("--parser-only", action="store_true", help="skip certificate builds")
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    parser_checks()
    if args.parser_only:
        return
    if args.anvil:
        from allowance_fixture import chain
    with TemporaryDirectory() as tmp, chain.anvil() if args.anvil else nullcontext() as rpc:
        work = Path(tmp)
        one = deploy_assets(rpc, 1) if rpc else (CLIENT, CREATOR, TRADER, X)
        batch = collection(addresses=one)
        refused = "Fixed token forecast failed"
        expected = [("balance()", [7], [BALANCE]), ("collect(uint256)", [], [PULL])]
        if args.sequential:
            exhausted = dict(batch, sequential=True)
            batch = dict(exhausted, requests=batch["requests"][:3])
            expected.append(("balance()", [107], [BALANCE]))
            negatives = [(exhausted, refused)]
        else:
            expected *= 2
            other = collection(addresses=one)
            other["certifiedTokens"][0]["approvals"][0]["spender"] = one[1]
            negatives = [(collection(allowance=99, addresses=one), refused), (other, refused),
                         (dict(batch, requests=[request("0xce3f865f", sender=one[2])]), refused),
                         (dict(batch, certifiedTokens=batch["certifiedTokens"] * 2), "Duplicate certified token address")]
        check_cli(work, "Collection", batch, expected, negatives, rpc)

        two = deploy_assets(rpc, 2) if rpc else (CLIENT, CREATOR, TRADER, X, Y)
        batch, invalid = share_pool(addresses=two), share_pool(minimum=182, addresses=two)
        expected = [("quoteX(uint256)", [181], [BALANCE, BALANCE]),
                    ("sellX(uint256,uint256)", [], [BALANCE, BALANCE, PULL, BALANCE, SEND])]
        if args.sequential:
            for data in (batch, invalid):
                data["sequential"] = True
                data["requests"].append(data["requests"][0])
            # Post-sale reserves are 1100 X and 1819 Y.
            expected.append(("quoteX(uint256)", [151], [BALANCE, BALANCE]))
        check_cli(work, "SharePool", batch, expected, [(invalid, refused)], rpc)


if __name__ == "__main__":
    main()
