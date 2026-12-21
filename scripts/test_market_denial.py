"""Run python3 -B scripts/test_market_denial.py from the repository root.

Requires the pinned Anvil from python3 bench/toolchain.py and the Lean
toolchain. Each DSL variant runs on a fresh local Cancun Anvil. External stubs
vary registry, reserve, peer and payment replies without changing the pool.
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


def selector_denials(rpc, m, tx, mode, labels):
    """Nonempty prefixes and unknown selectors sharing a real dispatch bucket."""
    pool = m.p[0]
    selectors = {int(data, 16): labels[name] for name, data in m.s.items() if name in labels and len(data) == 10}
    assert len(selectors) == 34
    entries = {*selectors.values(), labels["receive"]}
    request = tx(pool, "factoryAddress", [], value=1)
    payloads = set()
    for tag in selectors:
        for n in (1, 2, 3):
            payloads.add(tag.to_bytes(4, "big")[:n])
        # Exercise the signature check after indexing an occupied bucket.
        # Keep the high bits and vary the low 16. A payable call with a full
        # argument tail cannot be rejected solely for a short payload.
        slot = market.bucket.index(mode, tag)
        start = tag & ~0xffff
        other = next(candidate for candidate in range(start, start + 65536)
                     if candidate not in selectors and market.bucket.index(mode, candidate) == slot)
        payloads.add(other.to_bytes(4, "big") + bytes(32 * 8))
    for data in sorted(payloads):
        result = rpc.call("debug_traceCall", dict(request, data="0x" + data.hex()), "latest", {
            "disableStorage": True, "disableMemory": True})
        steps = result["structLogs"]
        assert steps[-1]["op"] == "REVERT" and int(steps[-1]["stack"][-2], 16) == 0, data
        assert all(s["depth"] == 1 and s["pc"] not in entries and s["op"] not in
                   ("SLOAD", "SSTORE", "TSTORE", "CALL", "STATICCALL") for s in steps), data
    print(f"Verified {len(payloads)} truncated and unknown selector refusals before method entry")


def exhaust(rpc, request, steps=None):
    """Stop just before the last instruction of a known return or revert."""
    if steps is None:
        steps = rpc.call("debug_traceCall", request, "latest", {
            "disableStorage": True, "disableMemory": True})["structLogs"]
    last = steps[-1]
    assert last["depth"] == 1 and last["op"] in ("RETURN", "REVERT", "STOP")
    gas = int(request["gas"], 16) - int(str(last["gas"]), 0) - 1
    low = rpc.call("debug_traceCall", {**request, "gas": hex(gas)}, "latest", {"tracer": "callTracer"})
    assert "out of gas" in low.get("error", "").lower(), low
    return list(v1.children(low))


def before_launch(rpc):
    """Check the gas and stack boundaries before entering a child."""
    parent, callee = v1.address(200), v1.address(201)

    def trace(code, gas):
        rpc.call("anvil_setCode", parent, "0x" + code.hex())
        result = rpc.call("debug_traceCall", {"to": parent, "gas": hex(21_000 + gas)}, "latest", {})
        assert result["structLogs"]
        return result["failed"], result["structLogs"]

    # SSTORE can require more gas than it spends. The arithmetic
    # threshold of a no-op cold store is 2301 even though it costs 2200.
    for prefix, op, pushed, threshold, spent in (
            ("5f54", "SLOAD", 2, 2100, 2100), ("5f5f55", "SSTORE", 4, 2301, 2200),
            ("60015f55", "SSTORE", 5, 22100, 22100), ("600151", "MLOAD", 3, 9, 9),
            ("5f5f5d", "TSTORE", 4, 100, 100), ("5a", "GAS", 0, 2, 2),
            ("60015fa0", "LOG0", 5, 386, 386)):
        for delta in (-1, 0, 1):
            failed, steps = trace(bytes.fromhex(prefix + "00"), pushed + threshold + delta)
            last = steps[-1]
            assert failed == (delta < 0) and last["op"] == (op if failed else "STOP")
            assert int(str(last["gas"]), 0) == threshold + delta - (0 if failed else spent)
    for prefix in ("54", "55", "5f56", "fe"):
        for gas in (5000, 100000):
            assert trace(bytes.fromhex(prefix), gas)[0]

    for op, name in ((241, "CALL"), (244, "DELEGATECALL"), (250, "STATICCALL")):
        failed, steps = trace(bytes([op]), 40_000)
        assert failed and [s["op"] for s in steps] == [name]
        for offset, size in ((0, 0), (1, 31), (1, 32), (32, 0), (255, 255)):
            words = (offset + size + 31) // 32 if size else 0
            fee = 2600 + 3 * words + words * words // 512
            pushed = 3 * 3 + 2 * (3 + (op == 241))
            code = bytes([96, size, 96, offset, 95, 95] + [95] * (op == 241) + [96, 50, 95, op, 0])
            for left in (-1, 0, 1):
                failed, steps = trace(code, pushed + fee + left)
                call = next(s for s in steps if s["op"] == name)
                assert int(str(call["gas"]), 0) == fee + left
                assert failed == (left < 0)
                assert steps[-1]["op"] == (name if failed else "STOP")
                if not failed:
                    assert int(str(steps[-1]["gas"]), 0) == left
    # A value-bearing CALL in a read-only frame aborts that frame. The
    # outer STATICCALL sees status zero and completes normally.
    code = bytes([95, 95, 95, 95, 96, 1, 96, 50, 95, 241, 0])
    rpc.call("anvil_setCode", callee, "0x" + code.hex())
    failed, steps = trace(bytes([95, 95, 95, 95, 96, 201, 90, 250, 0]), 80_000)
    assert not failed and [s["op"] for s in steps if s["depth"] == 2][-1] == "CALL"
    assert steps[-1]["op"] == "STOP" and int(steps[-1]["stack"][-1], 16) == 0
    for address in (parent, callee):
        rpc.call("anvil_setCode", address, "0x")


def first_launch(rpc, request):
    """Replay a quote at and one gas below the first cold STATICCALL."""
    def trace(params):
        return rpc.call("debug_traceCall", params, "latest", {"disableMemory": True, "disableStorage": True})

    normal = trace(request)
    site = next(s for s in normal["structLogs"] if s["op"] == "STATICCALL")
    assert site["depth"] == 1
    minimum = int(request["gas"], 16) - int(str(site["gas"]), 0) + 2600
    for left in (-1, 0):
        candidate = dict(request, gas=hex(minimum + left))
        low = trace(candidate)
        steps = [s for s in low["structLogs"] if s["depth"] == 1]
        call = next(s for s in steps if s["op"] == "STATICCALL")
        history = rpc.call("debug_traceCall", candidate, "latest", {"tracer": "callTracer"})
        assert low["failed"] and call["pc"] == site["pc"] and int(str(call["gas"]), 0) == 2600 + left
        assert len(list(v1.children(history))) == int(left == 0), history
        assert (steps[-1]["pc"] == site["pc"]) == (left < 0)


def refusal_gas(rpc, handler, reject):
    """Check the copied boolean continuation in isolation on Cancun."""
    parent, target = v1.address(200), v1.address(50)
    assert len(handler) == 16 and reject < 256

    def gas(step):
        return int(str(step["gas"]), 0)

    # A value transfer from this unfunded parent refuses locally. A
    # zero-value CALL enters the target and its INVALID returns status 0.
    rpc.call("anvil_setCode", target, "0xfe")
    for width in (0, 1, 31, 32, 33):
        for value in (0, 1):
            prefix = bytes([95, 92, 96, reject, 87, 96, width, 95, 95, 95, 96, value, 96, 50, 95, 241])
            runtime = (prefix + handler).ljust(reject, b"\0") + bytes([91, 95, 95, 253])
            rpc.call("anvil_setCode", parent, "0x" + runtime.hex())
            trace = rpc.call("debug_traceCall", {"to": parent, "gas": hex(120000)}, "latest", {})
            steps = [s for s in trace["structLogs"] if s["depth"] == 1]
            start = next(i for i, s in enumerate(steps) if s["op"] == "CALL") + 1
            load = next(i for i, s in enumerate(steps) if s["op"] == "MLOAD")
            assert (len(steps) == len(trace["structLogs"])) == bool(value)
            assert trace["failed"] and steps[-1]["op"] == "REVERT"
            assert gas(steps[load]) - gas(steps[load+1]) == (3 if width else 6)
            assert gas(steps[start]) - gas(steps[-1]) == (46 if width else 49)
            if not value:
                exhaust(rpc, {"to": parent, "gas": hex(120000)}, steps)

    # Copy requested slices into a stale word equal to one. The boolean
    # handler tests MLOAD(0), even when the call returned a complete word.
    for length, word, op in ((32, 0, 243), (32, 1, 243), (32, 2, 243), (31, 1, 243), (32, 1, 253)):
        child = bytes([96, word, 95, 82, 96, length, 95, op])
        rpc.call("anvil_setCode", target, "0x" + child.hex())
        for offset, width in ((0, 0), (0, 31), (0, 32), (1, 30), (1, 31), (32, 32)):
            head = bytearray([96, 1, 95, 82, 96, 0, 96, width, 96, offset, 95, 95, 95, 96, 50, 90, 241])
            head[5] = len(head) + len(handler)  # return JUMPDEST just before STOP
            code = (head + handler + bytes([91, 0])).ljust(reject, b"\0") + bytes([91, 95, 95, 253])
            rpc.call("anvil_setCode", parent, "0x" + code.hex())
            trace = rpc.call("debug_traceCall", {"to": parent, "gas": hex(120000)}, "latest", {})
            steps = [s for s in trace["structLogs"] if s["depth"] == 1]
            memory = bytearray(v1.word(1))
            copied = v1.word(word)[:min(width, length)]
            memory[offset:offset+len(copied)] = copied
            value = int.from_bytes(memory[:32], "big")
            load = next(i for i, s in enumerate(steps) if s["op"] == "MLOAD")
            assert gas(steps[load]) - gas(steps[load+1]) == 3
            assert int(steps[load+1]["stack"][-1], 16) == value
            deny = op == 253 or length < 32 or value != 1
            assert trace["failed"] == deny and steps[-1]["op"] == ("REVERT" if deny else "STOP")
            if deny:
                start = next(i for i, s in enumerate(steps) if s["op"] == "CALL") + 1
                assert gas(steps[start]) - gas(steps[-1]) == 46
    rpc.call("anvil_setCode", parent, "0x")
    rpc.call("anvil_setCode", target, "0x")


def instruction_cuts(rpc, request, covered):
    """Cut a gas-independent prefix on both sides of each reachable threshold."""
    def trace(req):
        return rpc.call("debug_traceCall", req, "latest", {
            "disableStorage": True, "disableMemory": True, "disableStack": True})

    floor = 0
    for index, item in enumerate(trace(request)["structLogs"]):
        op = item["op"]
        if op in {"GAS", "CALL", "STATICCALL", "DELEGATECALL", "STOP", "RETURN", "REVERT"}:
            break
        cost = int(str(item["gasCost"]), 0)
        need = max(cost, 2301 if op == "SSTORE" else 0)
        threshold = int(request["gas"], 16) - int(str(item["gas"]), 0) + need
        # An earlier SSTORE can already require a larger initial budget.
        if need and threshold > floor and op not in covered:
            low = trace(dict(request, gas=hex(threshold - 1)))
            end = low["structLogs"][-1]
            assert low["failed"] and len(low["structLogs"]) == index + 1
            assert end["pc"] == item["pc"] and int(str(end["gas"]), 0) == need - 1
            paid = trace(dict(request, gas=hex(threshold)))["structLogs"]
            assert paid[index]["pc"] == item["pc"] and int(str(paid[index+1]["gas"]), 0) == need - cost
            covered.add(op)
        floor = max(floor, threshold)


def local_denials(rpc, m, tx):
    """All local selectors reject value. Updates can also reject after a storage read."""
    pool, token = m.p[0], m.t[0]
    sender, other = m.users[:2]
    args = {**dict.fromkeys(v1.VIEWS, []), "balanceOf": [sender], "allowance": [other, sender],
            "setup": [token], "transfer": [other, 1], "approve": [other, 1],
            "transferFrom": [sender, other, 1]}
    assert len(args) == 12

    def revert(call, *, reads=False):
        result = rpc.call("debug_traceCall", call, "latest", {
            "disableStorage": True, "disableMemory": True})
        steps = result["structLogs"]
        assert steps[-1]["op"] == "REVERT" and int(steps[-1]["stack"][-2], 16) == 0, call
        assert all(s["depth"] == 1 for s in steps)
        assert any(s["op"] == "SLOAD" for s in steps) == reads, call

    covered = set()
    for method, values in args.items():
        instruction_cuts(rpc, tx(pool, method, values), covered)
        assert exhaust(rpc, tx(pool, method, values)) == []
        revert(tx(pool, method, values, value=1))
        if values:
            revert(tx(pool, method, values[:-1]))
    assert {"TLOAD", "SLOAD", "SSTORE", "KECCAK256", "LOG3", "JUMPI", "MSTORE"} <= covered, covered
    print(f"Verified both sides of {len(covered)} instruction gas thresholds on local methods")
    # Already initialized. Neither an overdraft on a self-transfer nor
    # a transferFrom against a zero allowance may pass.
    revert(tx(pool, "setup", [token]), reads=True)
    revert(tx(pool, "transfer", [sender, v1.MAX]), reads=True)
    revert(tx(pool, "transferFrom", [sender, other, 1]), reads=True)
    assert rpc.query(tx(pool, "transfer", [sender, 1])) == v1.result(1)
    print("Verified 18 local ABI refusals, 12 local exceptions, 3 state-dependent refusals and a funded self-transfer")


def quote_denials(rpc, m, tx, balance):
    """A nested getter sees the entry state during an unlocked quotation."""
    pool, target = v1.address(m.p[0]), v1.address(m.t[0])
    view = v1.calldata(m.s, "factoryAddress", [])
    reserve = v1.calldata(m.s, "balanceOf", [m.p[0]])
    expected = rpc.query(tx(m.p[0], "factoryAddress", []))
    assert expected == v1.result(m.f)
    view_call = v1.push(int(view, 16)) + bytes.fromhex("5f525f5f6004601c335afa50")
    original = rpc.call("eth_getCode", target, "latest")
    checks = successes = 0
    normal = {}
    for name in v1.QUOTES:
        for request in [tx(m.p[0], name, []), tx(m.p[0], name, [1], 1), tx(m.p[0], name, [0])]:
            trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
            assert trace["error"] == "execution reverted" and trace.get("output", "0x") == "0x"
            assert not list(v1.children(trace))
            checks += 1
        request = tx(m.p[0], name, [v1.UNIT])
        first_launch(rpc, request)
        normal[name] = rpc.query(request)
        assert normal[name][0]
    try:
        # Repeat each successful quote with a nested getter and the actual reserve.
        for data, halt, amount in [(b"", 0xf3, 1), (bytes(31), 0xf3, 1), (v1.word(1), 0xfd, 1),
                                   (b"", 0xfe, 1), (bytes(32), 0xf3, 1), (v1.word(v1.ETH), 0xf3, v1.MAX),
                                   (v1.word(balance), 0xf3, v1.UNIT)]:
            code = view_call + v1.push(int.from_bytes(data, "big")) + bytes.fromhex("5f52")
            code += v1.push(len(data)) + bytes([0x5f, halt])
            rpc.call("anvil_setCode", target, "0x" + code.hex())
            for name in v1.QUOTES:
                request = tx(m.p[0], name, [amount])
                trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
                if data == v1.word(balance):
                    assert not trace.get("error") and trace["output"] == normal[name][1]
                    successes += 1
                else:
                    assert trace["error"] == "execution reverted" and trace.get("output", "0x") == "0x"
                read, nested = v1.children(trace)
                assert read[:5] == ("STATICCALL", pool, target, reserve, 0)
                assert bool(read[5]) == (halt != 0xf3) and read[6] == "0x" + data.hex()
                assert nested == ("STATICCALL", target, pool, view, 0, None, expected[1]), nested
                steps = rpc.call("debug_traceCall", request, "latest", {
                    "disableStorage": True, "disableMemory": True})["structLogs"]
                assert not any(s["op"] in ("SSTORE", "TSTORE") for s in steps)
                assert any(s["depth"] == 3 and s["op"] == "SLOAD" for s in steps)
                if data == v1.word(balance):
                    assert exhaust(rpc, request, steps) == [read, nested]
                checks += 1
    finally:
        rpc.call("anvil_setCode", target, original)
    assert successes == 4 and checks == 40
    print("Verified 36 quotation refusals, 4 successes and 4 parent exceptions including 32 successful nested reads")


def interaction_denials(rpc, m, tx, plan):
    """Check liquidity, swaps, routes, nested observations, rollback and costs."""
    routes = plan["routes"]
    pool, factory = v1.address(m.p[0]), v1.address(m.f)
    asset, peer = m.t[1], m.p[1]
    query = v1.calldata(m.s, "getExchange", [asset])
    # A nested public view normally succeeds. The very same query during
    # an external pricing read or registry lookup must be refused.
    view = v1.calldata(m.s, "factoryAddress", [])
    assert rpc.query(tx(m.p[0], "factoryAddress", [])) == v1.result(m.f)
    view_call = (v1.push(int(view, 16)) + bytes.fromhex("5f52")  # memory[28:32] = selector
                 + bytes.fromhex("5f5f6004601c335afa50"))  # STATICCALL caller, no output
    word = v1.word(peer)
    checks = strict_quotes = entry_refusals = 0

    def refused_at_entry(call):
        nonlocal entry_refusals
        # Keep the selected route while testing malformed arguments.
        assert call["data"][:10] == request["data"][:10]
        result = rpc.call("debug_traceCall", call, "latest", {
            "disableStorage": True, "disableMemory": True})
        steps = result["structLogs"]
        assert steps[-1]["op"] == "REVERT" and int(steps[-1]["stack"][-2], 16) == 0
        assert all(step["depth"] == 1 and step["op"] not in ("TSTORE", "CALL", "STATICCALL")
                   for step in steps)
        entry_refusals += 1

    failures = [(b"", 0xf3, 32), (word[:31], 0xf3, 32), (word, 0xfd, 32), (b"", 0xfe, 32)]
    factory_read = ("STATICCALL", pool, factory, query, 0, None, "0x" + word.hex())

    def check(target, query, previous, faults, *, payment=False, peer_value=None):
        nonlocal checks
        sending = payment or peer_value is not None
        stipend = sending and query == "0x"

        def snapshot():
            return tuple(account(rpc, addr) for addr in {pool, target, v1.address(m.t[0])})

        original = rpc.call("eth_getCode", target, "latest")
        try:
            for payload, halt, cost in faults:
                code = view_call + v1.push(int.from_bytes(payload.ljust(32, b"\0"), "big")) + bytes.fromhex("5f52")
                code += v1.push(len(payload)) + bytes([0x5f, halt])
                if sending and not stipend:
                    # A normal reserve or quote on STATICCALL. On CALL, first
                    # change storage and emit an event to exercise rollback.
                    reserve = v1.push(2 * eth if payment else 1) + bytes.fromhex("5f5260205ff3")
                    branch = bytes.fromhex("602436141560") + bytes([8 + len(reserve), 0x57])
                    code = branch + reserve + bytes.fromhex("5b606460f1555f5fa0") + code
                rpc.call("anvil_setCode", target, "0x" + code.hex())
                before = snapshot()
                receipt = rpc.send(request)
                assert receipt["status"] == "0x0" and not receipt["logs"]
                assert before == snapshot()
                digest = receipt["transactionHash"]
                trace = rpc.call("debug_traceTransaction", digest, {"tracer": "callTracer"})
                assert trace["error"] == "execution reverted" and trace.get("output", "0x") == "0x"
                children = list(v1.children(trace))
                assert children[:len(previous)] == previous, children
                read, nested = children[len(previous):]
                assert nested == ("STATICCALL", target, pool, view, 0, "execution reverted", "0x"), nested
                assert read[:5] == ("CALL" if sending else "STATICCALL", pool, target, query, peer_value or 0), read
                assert bool(read[5]) == (halt != 0xf3) and read[6] == "0x" + payload.hex(), read
                steps = rpc.call("debug_traceTransaction", digest, {
                    "disableStorage": True, "disableMemory": True})["structLogs"]
                parent = [step for step in steps if step["depth"] == 1]
                resumes = [i + 1 for i, step in enumerate(parent) if step["op"] in ("STATICCALL", "CALL")]
                if sending and not stipend:
                    effects = [step["op"] for step in steps if step["depth"] == 2 and
                               step["op"] in ("SSTORE", "LOG0", "LOG3")]
                    assert effects[-2:] == ["SSTORE", "LOG0"], effects
                    if peer_value is not None:
                        # A successful transferFrom precedes the failed peer payment.
                        assert "SSTORE" in effects[:-2] and "LOG3" in effects[:-2], effects
                assert len(resumes) == sum(call[1] == pool for call in previous) + 1
                resume = resumes[-1]
                # Check each nested view independently, including the one inside a
                # successful quote before the final balanceOf.
                views = []
                for step in steps:
                    if step["depth"] == 2 and step["op"] == "STATICCALL":
                        views.append([])
                    if step["depth"] == 3:
                        views[-1].append(step)
                assert len(views) == sum(call[2] == pool for call in previous) + 1
                for locked in views:
                    assert locked[-1]["op"] == "REVERT" and not any(x["op"] == "SLOAD" for x in locked)
                    assert int(str(locked[0]["gas"]), 0) - int(str(locked[-1]["gas"]), 0) == 120
                assert parent[-1]["op"] == "REVERT"
                actual = int(str(parent[resume]["gas"]), 0) - int(str(parent[-1]["gas"]), 0)
                assert actual == cost, (method, halt, cost, actual)
                checks += 1
        finally:
            rpc.call("anvil_setCode", target, original)

    # The first issue must read the registry before accepting payment.
    # A different clean address and a dirty address take distinct exits.
    target = v1.address(m.t[0])
    sender = m.users[0]
    eth = 5 * v1.ETH
    # The token reads back into the pool on both balanceOf and payment.
    # Report the real reserve for a 36-byte read and true for a transfer.
    reserve = v1.push(2 * eth) + bytes.fromhex("5f5260205ff3")
    offset = len(view_call) + 8 + len(reserve)
    nested_token = view_call + bytes.fromhex("602436141560") + bytes([offset, 0x57])
    nested_token += reserve + bytes.fromhex("5b60015f5260205ff3")
    blocked = ("STATICCALL", target, pool, view, 0, "execution reverted", "0x")

    def interrupted_lp(payment, before):
        original = rpc.call("eth_getCode", target, "latest")
        try:
            rpc.call("anvil_setCode", target, "0x" + nested_token.hex())
            trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
            children = before.copy()
            if children[0][2] == target:
                children.insert(1, blocked)
            children.extend([("CALL", pool, target, payment, 0, None, v1.result(1)[1]), blocked])
            assert not trace.get("error") and list(v1.children(trace)) == children, trace
            assert exhaust(rpc, request) == children, method
        finally:
            rpc.call("anvil_setCode", target, original)

    method = "addLiquidity"
    request = tx(m.p[0], method, [0, 2 * eth, v1.FUTURE], eth)
    assert rpc.query(request) == v1.result(eth)
    registry = v1.calldata(m.s, "getExchange", [m.t[0]])
    check(factory, registry, [], failures + [(v1.word((1 << 160) | peer), 0xf3, 59),
                                            (word, 0xf3, 89)])
    charge_faults = [(payload, halt, 46) for payload, halt, _ in failures]
    charge_faults += [(v1.word(n), 0xf3, 46) for n in (0, 2)]
    previous = [("STATICCALL", pool, factory, registry, 0, None, v1.result(m.p[0])[1])]
    take = v1.calldata(m.s, "transferFrom", [sender, m.p[0], 2 * eth])
    check(target, take, previous, charge_faults, payment=True)
    interrupted_lp(take, previous)
    assert rpc.send(request)["status"] == "0x1"
    assert v1.balance(rpc, m.p[0]) == eth
    balance = v1.calldata(m.s, "balanceOf", [m.p[0]])
    previous = [("STATICCALL", pool, target, balance, 0, None, v1.result(2 * eth)[1])]
    request = tx(m.p[0], method, [1, 100, v1.FUTURE], 10)
    assert rpc.query(request) == v1.result(10)
    check(target, balance, [], failures)
    take = v1.calldata(m.s, "transferFrom", [sender, m.p[0], 21])
    check(target, take, previous, charge_faults, payment=True)
    interrupted_lp(take, previous)

    # Both products fit exactly. Adding one to the quotient is the only
    # overflowing operation and must not produce a wrapped transfer.
    try:
        rpc.call("anvil_setBalance", pool, "0x1")
        request = tx(m.p[0], method, [1, v1.MAX, v1.FUTURE], 1)
        check(target, balance, [], [(v1.word(v1.MAX), 0xf3, 234)])
    finally:
        rpc.call("anvil_setBalance", pool, hex(eth))

    method = "removeLiquidity"
    request = tx(m.p[0], method, [10, 1, 1, v1.FUTURE])
    assert rpc.query(request) == v1.result(10, 20)
    check(target, balance, [], failures)
    previous.append(("CALL", pool, v1.address(sender), "0x", 10, None, "0x"))
    give = v1.calldata(m.s, "transfer", [sender, 20])
    check(target, give, previous, charge_faults, payment=True)
    interrupted_lp(give, previous)
    print("Verified 3 LP parent exceptions and 5 blocked nested views after reserve and payment calls")
    assert checks == 33
    print(f"Verified {checks} LP refusals including initial issue, overflow, payment rollback and blocked views")
    checks = 0

    assert len(routes) == 8 and sum(row["lookup"] for row in routes) == 4
    for row in routes:
        method = row["name"]
        args = [1, 1, 1, v1.FUTURE] + ([m.users[1]] if "Transfer" in method else [])
        request = tx(m.p[0], method, args + [asset if row["lookup"] else peer])
        data = request["data"]
        refused_at_entry(dict(request, data=data[:-2]))
        refused_at_entry(dict(request, data=data[:-64] + "80" + data[-62:]))
        refused_at_entry(dict(request, value="0x1"))
        # A source edit may introduce an initial predicate on the argument
        # supplied to the registry. Do not move any test across that read.
        for op, index in row["guards"]:
            fault = args + [asset if row["lookup"] else peer]
            fault[index] = m.p[0] if op == "notSelf" else 0
            refused_at_entry(tx(m.p[0], method, fault))
        previous = [factory_read] if row["lookup"] else []
        if row["path"] == "Input":
            target, data = v1.address(m.t[0]), v1.calldata(m.s, "balanceOf", [m.p[0]])
        else:
            target, data = v1.address(peer), v1.calldata(m.s, "getEthToTokenOutputPrice", [1])
        control = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
        children = list(v1.children(control))
        assert children[:len(previous)] == previous, children
        assert children[len(previous)][:5] == ("STATICCALL", pool, target, data, 0), children
        if row["lookup"]:
            # Only the registry is required to return a clean address.
            dirty = v1.word((1 << 160) | peer)
            check(factory, query, [], failures + [(dirty, 0xf3, 59)])
        check(target, data, previous, failures)
        # A valid uint256 reply can still fail the arithmetic in the caller.
        # Cost from STATICCALL return to REVERT includes the decoder, jump,
        # operand setup, checked arithmetic and shared rejection block.
        arithmetic = 38 + 101 + 5
        if row["path"] == "Input":
            cost = arithmetic + 31
            # The middle reserve fits after multiplying by 1000. Adding 997
            # for one sold token is the operation that crosses the bound.
            boundary = v1.MAX // 1000
            assert boundary * 1000 <= v1.MAX < boundary * 1000 + 997
            check(target, data, previous, [(v1.word(n), 0xf3, cost) for n in (0, boundary, v1.MAX)])
            # One sold token is worth zero ETH. The minimum is one.
            assert v1.quote(False, 2 * eth, eth, 1) == 0
            check(target, data, previous, [(v1.word(2 * eth), 0xf3, 229)])
            continue

        # Keep the whole peer subtree when balanceOf or the subsequent
        # calculation fails. Zero is a valid ABI word from an untrusted peer.
        def quoted(n, cases):
            original = rpc.call("eth_getCode", target, "latest")
            try:
                code = view_call + v1.push(n) + bytes.fromhex("5f5260205ff3")
                rpc.call("anvil_setCode", target, "0x" + code.hex())
                prefix = previous + [("STATICCALL", pool, target, data, 0, None, v1.result(n)[1]),
                                     ("STATICCALL", target, pool, view, 0, "execution reverted", "0x")]
                check(v1.address(m.t[0]), v1.calldata(m.s, "balanceOf", [m.p[0]]), prefix, cases)
            finally:
                rpc.call("anvil_setCode", target, original)

        quoted(0, failures + [(v1.word(0), 0xf3, 38 + 41)])  # early empty reserve
        quoted(1, [(v1.word(v1.MAX), 0xf3, arithmetic + 47)])  # numerator overflow
        for quote in (eth, eth + 1):  # zero denominator and reserve underflow
            quoted(quote, [(v1.word(1), 0xf3, arithmetic + 47)])
        # A price above maxTokens, then a price within the bound but
        # a peer quote above maxEth. Neither may attempt a token transfer.
        assert v1.quote(True, 2 * eth, eth, 1) > 1
        tight = any(test["slot"] == 2 and test["strict"] for test in row["limits"])
        output_cost = 269 if tight else 266
        quoted(1, [(v1.word(2 * eth), 0xf3, output_cost)])
        assert v1.quote(True, 1, eth, 2) == 1
        quoted(2, [(v1.word(1), 0xf3, output_cost)])
        if tight:
            # Only the modified bound fails at equality on both operands.
            assert v1.quote(True, 1, eth, 1) == 1
            quoted(1, [(v1.word(1), 0xf3, output_cost)])
            strict_quotes += 1
    # All methods must reject token failures before paying the peer. An
    # exact-output request obtains a valid quote before reading balanceOf.
    target, exchange = v1.address(m.t[0]), v1.address(peer)
    original = rpc.call("eth_getCode", exchange, "latest")
    reply = bytes.fromhex("60015f5260205ff3")
    blocked_peer = ("STATICCALL", exchange, pool, view, 0, "execution reverted", "0x")
    interrupted = nested = 0
    try:
        rpc.call("anvil_setCode", exchange, "0x" + reply.hex())
        for row in routes:
            method, exact_in = row["name"], row["path"] == "Input"
            args = ([10, 1, 1] if exact_in else [1, 10, 3]) + [v1.FUTURE]
            if "Transfer" in method:
                args.append(m.users[1])
            request = tx(m.p[0], method, args + [asset if row["lookup"] else peer])
            previous = [factory_read] if row["lookup"] else []
            if not exact_in:
                data = v1.calldata(m.s, "getEthToTokenOutputPrice", [1])
                previous.append(("STATICCALL", pool, exchange, data, 0, None, v1.result(1)[1]))
            balance = v1.calldata(m.s, "balanceOf", [m.p[0]])
            previous.append(("STATICCALL", pool, target, balance, 0, None, v1.result(2 * eth)[1]))
            sold = 10 if exact_in else v1.quote(True, 2 * eth, eth, 1)
            data = v1.calldata(m.s, "transferFrom", [m.users[0], m.p[0], sold])
            check(target, data, previous, charge_faults, payment=True)
            # Restore the real token. Only the final child refuses the payment.
            assert rpc.query(request) == v1.result(1 if exact_in else sold)
            previous.append(("CALL", pool, target, data, 0, None, v1.result(1)[1]))
            receiver = m.users[1] if "Transfer" in method else m.users[0]
            selector = "ethToTokenTransferInput" if exact_in else "ethToTokenTransferOutput"
            transfer = v1.calldata(m.s, selector, [1, v1.FUTURE, receiver])
            fee = v1.quote(False, 2 * eth, eth, 10) if exact_in else 1
            check(exchange, transfer, previous, failures, peer_value=fee)
            # A peer can call back both during a static quote and when
            # receiving ETH. Exhaust the parent after the last payment.
            rpc.call("anvil_setCode", exchange, "0x" + (view_call + reply).hex())
            children = previous.copy()
            if not exact_in:
                children.insert(int(row["lookup"]) + 1, blocked_peer)
            children.extend([("CALL", pool, exchange, transfer, fee, None, v1.result(1)[1]), blocked_peer])
            trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
            assert not trace.get("error") and list(v1.children(trace)) == children, trace
            assert exhaust(rpc, request) == children, method
            interrupted += 1
            nested += children.count(blocked_peer)
            rpc.call("anvil_setCode", exchange, "0x" + reply.hex())
    finally:
        rpc.call("anvil_setCode", exchange, original)
    assert interrupted == 8 and nested == 12
    print("Verified 8 routed parent exceptions and 12 blocked nested views during peer quotes and payments")
    assert strict_quotes in (0, 4)
    limits = 4 + 4 * 2 + strict_quotes
    reads, prices = 4 * 5 + 8 * 4 + 4 * 4, 4 * 3 + 4 * 4
    payments = len(routes) * len(charge_faults)
    peers = len(routes) * len(failures)
    assert checks == reads + prices + limits + payments + peers
    assert entry_refusals == sum(3 + len(row["guards"]) for row in routes)
    print(f"Verified {entry_refusals} entry, {reads} read, {prices} arithmetic, {limits} limit, {payments} transferFrom "
          f"and {peers} peer payment failures with blocked views, gas and rollback")

    # Reuse the same failure oracle after every direct swap, including
    # receive. Before a rejected ERC-20 call the pool may already have
    # transferred ETH to the recipient or refunded the caller.
    checks = 0
    sender, recipient = m.users[:2]
    balance = v1.calldata(m.s, "balanceOf", [m.p[0]])
    original = rpc.call("eth_getCode", target, "latest")
    interrupted = 0
    for row in [*plan["direct"], dict(name="receive", path="ethInput", recipient=None)]:
        method = row["name"]
        buying, output = row["path"].startswith("eth"), row["path"].endswith("Output")
        dst = sender if row["recipient"] is None else recipient
        x, y = (eth, 2 * eth) if buying else (2 * eth, eth)
        price = v1.quote(output, x, y, 10)
        sold, bought = (price, 10) if output else (10, price)
        limit = sold + 1 if output else 1
        args = [10 if output else limit, v1.FUTURE] if buying else [10, limit, v1.FUTURE]
        if dst != sender:
            args.append(dst)
        request = tx(m.p[0], method, [] if method == "receive" else args,
                     (limit if output else sold) if buying else 0)
        assert rpc.query(request) == (v1.OK if method == "receive" else v1.result(price))
        previous = [("STATICCALL", pool, target, balance, 0, None, v1.result(2 * eth)[1])]
        if not buying or output:
            receiver, payment = (sender, limit - sold) if buying else (dst, bought)
            if receiver != sender:
                check(v1.address(receiver), "0x", previous, [(b"", 0xfd, 21)], peer_value=payment)
            previous.append(("CALL", pool, v1.address(receiver), "0x", payment, None, "0x"))
        data = (v1.calldata(m.s, "transfer", [dst, bought]) if buying else
                v1.calldata(m.s, "transferFrom", [sender, m.p[0], sold]))
        check(target, data, previous, charge_faults, payment=True)
        try:
            rpc.call("anvil_setCode", target, "0x" + nested_token.hex())
            trace = rpc.call("debug_traceCall", request, "latest", {"tracer": "callTracer"})
            assert not trace.get("error"), trace
            children = [previous[0], blocked, *previous[1:],
                        ("CALL", pool, target, data, 0, None, v1.result(1)[1]), blocked]
            assert list(v1.children(trace)) == children, trace
            assert exhaust(rpc, request) == children, method
            interrupted += 1
        finally:
            rpc.call("anvil_setCode", target, original)
    assert interrupted == 9
    print("Verified 9 direct parent exceptions and 18 blocked nested views after reserve and payment calls")
    assert checks == 9 * len(charge_faults) + 2
    print(f"Verified {checks} direct payment refusals including receive, refunds and blocked nested views")


def exercise(plan, strict):
    code, labels, mode = market.link_runtime(plan)
    with anvil("--steps-tracing") as node, ExitStack() as cleanup:
        rpc = v1.chain.RPC(node.conn.port)
        cleanup.callback(rpc.conn.close)
        if strict is None:
            before_launch(rpc)
        start = labels["perform"] + 7
        refusal_gas(rpc, code[start:start+16], labels["reject"])
        _, image, info = v1.images(rpc)
        info["users"] = rpc.call("eth_accounts")[:3]
        m = v1.Market(rpc, info, image, (v1.init(code), code))
        sender, recipient = m.users[:2]
        pool, token = m.p[0], m.t[0]
        eth, reserve = 5 * v1.ETH, 10 * v1.ETH

        def tx(target, method, args, value=0):
            return {"from": v1.address(sender), "to": v1.address(target),
                    "data": v1.calldata(m.s, method, args), "value": hex(value), "gas": hex(1_000_000)}

        for setup in (tx(m.f, "setup", [token]), tx(token, "approve", [pool, v1.MAX])):
            assert rpc.send(setup)["status"] == "0x1", setup

        interaction_denials(rpc, m, tx, plan)
        selector_denials(rpc, m, tx, mode, labels)
        local_denials(rpc, m, tx)
        quote_denials(rpc, m, tx, reserve)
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
    reordered = source.replace("sold <= maxTokens && eth <= maxEth", "eth < maxEth && sold <= maxTokens")
    assert reordered != source
    variants = [source, split_prices(guarded), split_prices(reordered, False, False)]
    policies = [None, "ethToTokenTransferInput", "ethToTokenSwapInput"]
    for plan, strict in zip(market.trade_plans(variants), policies, strict=True):
        exercise(plan, strict)
