"""Run python3 -B scripts/test_market_denial.py from the repository root.

Requires the pinned Anvil from python3 bench/toolchain.py and the Lean
toolchain. Each DSL variant runs on a fresh local Cancun Anvil. Token faults
change only how the deployed balanceOf returns after reading pool storage.
Factory stubs vary getExchange replies and never change the pool code.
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


def factory_denials(rpc, m, tx, routes):
    """Check the real factory call, nested observation, rollback and decoder charge."""
    pool, factory = v1.address(m.p[0]), v1.address(m.f)
    asset, peer = m.t[1], m.p[1]
    query = v1.calldata(m.s, "getExchange", [asset])
    original = rpc.call("eth_getCode", factory, "latest")
    # A nested public view normally succeeds. The very same query during
    # lookup must be refused, even if the registry later rolls back.
    view = v1.calldata(m.s, "factoryAddress", [])
    assert rpc.query(tx(m.p[0], "factoryAddress", [])) == v1.result(m.f)
    view_call = (v1.push(int(view, 16)) + bytes.fromhex("5f52")  # memory[28:32] = selector
                 + bytes.fromhex("5f5f6004601c335afa50"))  # STATICCALL caller, no output
    word = v1.word(peer)
    checks = 0
    lookups = [row["name"] for row in routes if row["lookup"]]
    assert len(lookups) == 4
    for method in lookups:
        args = [1, 1, 1, v1.FUTURE] + ([m.users[1]] if "Transfer" in method else []) + [asset]
        request = tx(m.p[0], method, args)
        # Control: a normal answer reaches the next read, even if the peer
        # has no liquidity. A bad reply must stop at getExchange.
        control = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
        children = list(v1.children(control))
        assert len(children) > 1 and children[0] == (
            "STATICCALL", pool, factory, query, 0, None, "0x" + word.hex()), children
        # The returned address shares the same low bits as a working peer.
        # With high bits set, rejection costs the address check as well.
        dirty = v1.word((1 << 160) | peer)
        try:
            for payload, halt, cost in ((b"", 0xf3, 32), (word[:31], 0xf3, 32),
                                        (dirty, 0xf3, 59), (word, 0xfd, 32), (b"", 0xfe, 32)):
                code = view_call + v1.push(int.from_bytes(payload.ljust(32, b"\0"), "big")) + bytes.fromhex("5f52")
                code += v1.push(len(payload)) + bytes([0x5f, halt])
                rpc.call("anvil_setCode", factory, "0x" + code.hex())
                before = account(rpc, pool), account(rpc, factory)
                receipt = rpc.send(request)
                assert receipt["status"] == "0x0" and not receipt["logs"]
                assert before == (account(rpc, pool), account(rpc, factory))
                digest = receipt["transactionHash"]
                trace = rpc.call("debug_traceTransaction", digest, {"tracer": "callTracer"})
                assert trace["error"] == "execution reverted" and trace.get("output", "0x") == "0x"
                read, nested = v1.children(trace)
                assert nested == ("STATICCALL", factory, pool, view, 0, "execution reverted", "0x"), nested
                assert read[:5] == ("STATICCALL", pool, factory, query, 0)
                assert bool(read[5]) == (halt != 0xf3) and read[6] == "0x" + payload.hex(), read
                steps = rpc.call("debug_traceTransaction", digest, {
                    "disableStorage": True, "disableMemory": True})["structLogs"]
                parent = [step for step in steps if step["depth"] == 1]
                resume, = [i + 1 for i, step in enumerate(parent) if step["op"] == "STATICCALL"]
                locked = [step for step in steps if step["depth"] == 3]
                assert locked[-1]["op"] == "REVERT" and not any(x["op"] == "SLOAD" for x in locked)
                assert int(str(locked[0]["gas"]), 0) - int(str(locked[-1]["gas"]), 0) == 120
                assert parent[-1]["op"] == "REVERT"
                actual = int(str(parent[resume]["gas"]), 0) - int(str(parent[-1]["gas"]), 0)
                assert actual == cost, (method, halt, cost, actual)
                checks += 1
        finally:
            rpc.call("anvil_setCode", factory, original)
    print(f"Verified {checks} failed lookups on {len(lookups)} routes, with blocked views, gas and rollback")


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

        factory_denials(rpc, m, tx, plan["routes"])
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
    guarded = source.replace("let target = findExchange(asset)",
                             "require asset != zero\n    let target = findExchange(asset)")
    assert guarded != source
    variants = [source, split_prices(guarded), split_prices(source, False, False)]
    policies = [None, "ethToTokenTransferInput", "ethToTokenSwapInput"]
    for plan, strict in zip(market.trade_plans(variants), policies, strict=True):
        exercise(plan, strict)
