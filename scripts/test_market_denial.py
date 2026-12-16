"""Run python3 -B scripts/test_market_denial.py from the repository root.

Requires the pinned Anvil from python3 bench/toolchain.py and the Lean
toolchain. Each DSL variant runs on a fresh local Cancun Anvil. Token faults
change only how the deployed balanceOf returns after reading pool storage.
"""
from contextlib import ExitStack
import os
import sys

from test_market_boundaries import DEFAULT, market, split_prices

sys.path.insert(0, str(market.ROOT / "bench"))
import v1_market as v1

sys.path.insert(0, str(market.ROOT))
from experiment.curve.bench import anvil


def account(rpc, address):
    proof = rpc.call("eth_getProof", address, [], "latest")
    return {key: proof[key] for key in ("balance", "storageHash", "codeHash", "nonce")}


def rejected(rpc, request, labels, route, *, token, slot, reply, error=None):
    """Check the committed transaction, its full call tree and the path to REVERT."""
    pool, sender = request["to"], request["from"]

    def snapshot():
        return account(rpc, pool), account(rpc, token)

    before = snapshot()
    funds = v1.balance(rpc, int(sender, 16))
    receipt = rpc.send(request)
    assert receipt["status"] == "0x0" and receipt["logs"] == [], receipt
    assert snapshot() == before
    gas = int(receipt["gasUsed"], 16) * int(receipt["effectiveGasPrice"], 16)
    assert funds - v1.balance(rpc, int(sender, 16)) == gas
    digest = receipt["transactionHash"]
    trace = rpc.call("debug_traceTransaction", digest, {"tracer": "callTracer"})
    assert (trace["from"], trace["to"], trace["input"]) == (sender, pool, request["data"])
    assert int(trace["value"], 16) == int(request["value"], 16) > 0
    assert trace["error"] == "execution reverted" and trace.get("output", "0x") == "0x"
    read, = v1.children(trace)
    assert read == ("STATICCALL", pool, token, "0x70a08231" + v1.word(int(pool, 16)).hex(),
                    0, error, reply), read

    steps = rpc.call("debug_traceTransaction", digest, {
        "disableStorage": True, "disableMemory": True})["structLogs"]
    child = [x for x in steps if x["depth"] == 2]
    assert [int(x["stack"][-1], 16) for x in child if x["op"] == "SLOAD"] == [int(slot, 16)]
    assert child[-1]["op"] == ("REVERT" if error else "RETURN")
    outer = [x for x in steps if x["depth"] == 1]
    assert [x["op"] for x in outer if x["op"] in ("TSTORE", "STATICCALL", "REVERT")] == [
        "TSTORE", "STATICCALL", "REVERT"]
    # Select the successive branches independently of relocated code addresses.
    expected = [route[0], route[1], "query", "queryCall", *route[2:], "reject"]
    names = {labels[key]: key for key in (route[0], "acquireEI", "acquireEO", "query",
             "queryCall", "eiReserve", "eoReserve", "priceInput", "priceOutput",
             "priceExit", "eiPrice", "eoPrice", "payToken", "refundExcess", "reject")}
    actual = [names[x["pc"]] for x in outer if x["pc"] in names]
    assert actual == expected, (expected, actual)
    return child[-1]["pc"], {names[x["pc"]]: [int(s, 16) for s in reversed(x["stack"])]
                             for x in outer if x["pc"] in names}


def exercise(plan, strict):
    code, labels, _ = market.link_runtime(plan)
    with anvil("--steps-tracing") as node, ExitStack() as cleanup:
        rpc = v1.chain.RPC(node.conn.port)
        cleanup.callback(rpc.conn.close)
        _, image, info = v1.images(rpc)
        info["users"] = rpc.call("eth_accounts")[:3]
        m = v1.Market(rpc, info, image, (v1.init(code), code))
        sender, recipient = m.users[:2]
        pool, token = m.p[0], m.t[0]
        eth, reserve = 5 * v1.ETH, 10 * v1.ETH

        def tx(target, method, args, value=0):
            return {"from": v1.address(sender), "to": v1.address(target),
                    "data": v1.calldata(m.s, method, args), "value": hex(value), "gas": hex(1_000_000)}

        for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX]),
                      tx(pool, "addLiquidity", [0, reserve, v1.FUTURE], eth)):
            assert rpc.send(setup)["status"] == "0x1", setup

        target = v1.address(token)
        normal = v1.result(reserve)[1]

        def deny(request, *path, reply=normal, error=None):
            return rejected(rpc, request, labels, path, token=target,
                            slot=m.token_slots["balanceOf", (pool,)], reply=reply, error=error)

        # Exact output of the entire reserve makes the denominator zero.
        output = "ethToTokenSwapOutput"
        end, stack = deny(tx(pool, output, [reserve, v1.FUTURE], v1.ETH),
                          output, "acquireEO", "eoReserve", "priceOutput")
        assert stack["priceOutput"][:3] == [eth, reserve, reserve]

        amount = v1.ETH
        price = v1.quote(False, eth, reserve, amount)
        swap, transfer = "ethToTokenSwapInput", "ethToTokenTransferInput"

        def order(name, minimum):
            args = [minimum, v1.FUTURE] + ([recipient] if name == transfer else [])
            return tx(pool, name, args, amount)

        # Find the return instruction from the actual child's trace. A short
        # success and a full-word REVERT exercise distinct reply checks.
        valid = order(swap, price - 1)
        original = rpc.call("eth_getCode", target, "latest")
        raw = bytes.fromhex(original[2:])
        assert raw[end-3:end+1] == bytes.fromhex("60205ff3")
        try:
            for pc, byte, reply, error in ((end-2, 31, normal[:-2], None),
                                            (end, 0xfd, normal, "execution reverted")):
                fault = bytearray(raw)
                fault[pc] = byte
                rpc.call("anvil_setCode", target, "0x" + fault.hex())
                deny(valid, swap, "acquireEI", reply=reply, error=error)
        finally:
            rpc.call("anvil_setCode", target, original)
        assert rpc.query(valid) == v1.result(price)

        # At equality only the caller with a strict DSL guard must reject.
        # The reference uses inclusive bounds for both so fail by one unit.
        denied = strict or swap
        allowed = transfer if denied == swap else swap
        minimum = price if strict else price + 1
        _, stack = deny(order(denied, minimum), denied, "acquireEI", "eiReserve",
                        "priceInput", "priceExit", "eiPrice")
        assert stack["eiPrice"][:2] == [price, minimum]
        assert rpc.query(order(denied, minimum - 1)) == v1.result(price)
        control = order(allowed, price)
        assert rpc.query(control) == v1.result(price)
        old_root = account(rpc, target)["storageHash"]
        receipt = rpc.send(control)
        assert account(rpc, target)["storageHash"] != old_root
        assert receipt["status"] == "0x1" and receipt["logs"]
        assert v1.balance(rpc, pool) == eth + amount
        assert rpc.query(tx(token, "balanceOf", [pool])) == v1.result(reserve - price)
        print(f"Market {strict or 'inclusive'}: short, revert, zero denominator, "
              f"{denied} limit and settlement control passed")


if __name__ == "__main__":
    tools = v1.toolchain
    tools.verify(tools.BIN / "anvil", tools.TOOLS["anvil"][1])
    os.environ["PATH"] = str(tools.BIN) + os.pathsep + os.environ["PATH"]
    source = DEFAULT.read_text()
    variants = [source, split_prices(source), split_prices(source, False, False)]
    policies = [None, "ethToTokenTransferInput", "ethToTokenSwapInput"]
    for plan, strict in zip(market.trade_plans(variants), policies, strict=True):
        exercise(plan, strict)
