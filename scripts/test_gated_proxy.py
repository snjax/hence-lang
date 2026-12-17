"""Exercise a transient proxy gate on Cancun, including a reentrant administrator.

    PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_gated_proxy.py
"""
# Import the proxy generator before the benchmark fixtures add bench/account_proxy.py.
from account_proxy import Config
from allowance_fixture import chain, create, word
from backend.generate import Image
from fixed_token_fixture import check_call
from run import MAX, check_gas_schedule, intrinsic


READ, ADD, ENTER, FAIL, LONG = range(1, 6)
UPGRADE = 0xd55ec697
TEMP = 99
PAYLOAD = "0x" + word(0x12345678) + word(11) + word(22) + "abcdabcd"


def data(selector):
    return f"0x{selector:08x}"


def result(value):
    return "0x" + word(value)


def probe(method, target, *, static=False, gas=200_000, value=0):
    """Send the last four bytes of the selector word. Keep going even on failure."""
    op = "STATICCALL" if static else "CALL"
    value = "" if static else str(value)
    return f"{method} 0 STORE 32 32 4 28 {value} {target} {gas} {op} POP"


def administrator():
    # An empty call is the callback from the delegated implementation, so CALLER
    # is the proxy. The driver supplies the proxy address as a single word.
    code = Image()
    code.emit("SIZE @drive JUMPI")
    for gas in (200_000, 119, 120):
        code.emit(probe(READ, "CALLER", static=True, gas=gas))
    code.emit(probe(ADD, "CALLER"))
    code.emit(probe(UPGRADE, "CALLER"))
    code.emit("STOP drive: DEST")
    code.emit(probe(UPGRADE, "0 LOAD", value=1))
    code.emit(probe(UPGRADE, "0 LOAD", static=True))
    code.emit(probe(ENTER, "0 LOAD", gas=1_000_000))
    code.emit(probe(READ, "0 LOAD", static=True))
    code.emit(probe(UPGRADE, "0 LOAD"))
    code.emit(probe(READ, "0 LOAD", static=True))
    code.emit("STOP")
    return code.link()


def implementation(admin, increment):
    # Deliberately omit any implementation-side entry guard. The ungated proxy
    # must expose the temporary value, allow a write and accept the admin switch.
    code = Image()
    for selector, label in ((READ, "read"), (ADD, "add"), (ENTER, "enter"), (FAIL, "fail"), (LONG, "long")):
        code.emit(f"0 LOAD 224 SHR {selector} EQ @{label} JUMPI")
    code.emit("0 0 REVERT read: DEST 0 SLOAD 0 STORE 32 0 RETURN")
    code.emit(f"add: DEST 0 SLOAD {increment} ADD 0 SSTORE @read JUMP")
    code.emit(f"enter: DEST 0 SLOAD {TEMP} 0 SSTORE 1 0 TSTORE")
    code.emit(probe(READ, "ADDRESS", static=True))
    code.emit(f"0 0 0 0 0 {admin} GAS CALL POP 0 0 TSTORE 0 SSTORE STOP")
    code.emit("fail: DEST 77 0 SSTORE 1 @payload JUMP long: DEST 0 payload: DEST")
    code.emit("0x12345678 0 STORE 11 32 STORE 22 64 STORE 0xabcdabcd 224 SHL 96 STORE")
    code.emit("@error JUMPI 100 0 RETURN error: DEST 100 0 REVERT")
    return code.link()


def exercise(rpc, *, wide, gated):
    owner, user = rpc.call("eth_accounts")[:2]
    admin = create(rpc, owner, administrator())
    first, second = [create(rpc, owner, implementation(admin, n)) for n in (1, 10)]
    runtime = Config.runtime_for(int(admin, 16), int(first, 16), int(second, 16), wide=wide, gated=gated)
    proxy = create(rpc, owner, runtime)
    tx = {"from": user, "to": proxy, "gas": hex(2_000_000)}

    def send(method, *, ok=True, reply="0x", target=proxy, fund=0):
        message = dict(tx, to=target, data=method, value=hex(fund))
        assert rpc.query(message) == (ok, reply), message
        receipt = rpc.send(message)
        assert receipt["status"] == hex(int(ok)) and not receipt["logs"], receipt
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert int(trace.get("value", "0x0"), 16) == fund, trace
        assert trace.get("output", "0x") == reply, trace
        assert trace.get("error") == (None if ok else "execution reverted"), trace
        return trace.get("calls", [])

    def state(value, version):
        slots = {0: value, MAX: version}
        rpc.check([("eth_getStorageAt", [addr, result(key), "latest"], result(n if addr == proxy else 0))
                   for addr in (proxy, first, second) for key, n in slots.items()], "delegated state")
        assert rpc.query(dict(tx, data=data(READ))) == (True, result(value))

    def view(frame, caller, implementation, value):
        ok = implementation is not None
        reply = result(value) if ok else "0x"
        children = check_call(frame, "STATICCALL", caller, proxy, data(READ), reply, ok)
        if ok:
            child, = children
            assert not check_call(child, "DELEGATECALL", proxy, implementation, data(READ), reply)
        else:
            assert not children

    state(0, 0)
    write, = send(data(ADD), reply=result(1))
    assert not check_call(write, "DELEGATECALL", proxy, first, data(ADD), result(1))
    assert not send(data(UPGRADE), ok=False)
    failed, = send(data(FAIL), ok=False, reply=PAYLOAD if wide else "0x")
    assert not check_call(failed, "DELEGATECALL", proxy, first, data(FAIL), PAYLOAD, False)
    if wide:
        returned, = send(data(LONG), reply=PAYLOAD)
        assert not check_call(returned, "DELEGATECALL", proxy, first, data(LONG), PAYLOAD)
    limit = intrinsic(bytes.fromhex(data(ADD)[2:])) + 119
    oog = rpc.send(dict(tx, data=data(ADD), gas=hex(limit)))
    assert oog["status"] == "0x0" and int(oog["gasUsed"], 16) == limit and not oog["logs"], oog
    trace = rpc.call("debug_traceTransaction", oog["transactionHash"], {"tracer": "callTracer"})
    assert "out of gas" in trace["error"].lower() and not trace.get("calls"), trace
    state(1, 0)

    # One transaction so that a successful second entry proves the explicit
    # TSTORE reset, independent of the reset at the transaction boundary.
    paid, static, enter, released, upgrade, upgraded = send(result(proxy), target=admin, fund=1)
    for frame, kind in ((paid, "CALL"), (static, "STATICCALL")):
        assert (frame["type"], frame["from"], frame["to"], frame["input"]) == (
            kind, admin, proxy, data(UPGRADE)), frame
        assert frame.get("error") and not frame.get("calls") and frame.get("output", "0x") == "0x", frame
    assert int(paid["value"], 16) == 1 and paid["error"] == "execution reverted", paid
    assert static["error"] == "StateChangeDuringStaticCall", static
    assert int(rpc.call("eth_getBalance", proxy, "latest"), 16) == 0
    delegate, = check_call(enter, "CALL", admin, proxy, data(ENTER))
    own, callback = check_call(delegate, "DELEGATECALL", proxy, first, data(ENTER))
    view(own, proxy, None if gated else first, TEMP)
    read, short, exact, add, change = check_call(callback, "CALL", proxy, admin, "0x")
    view(read, admin, None if gated else first, TEMP)
    # 115 gas for the gate, five for JUMPDEST PUSH0 PUSH0 REVERT.
    for frame, budget in ((short, 119), (exact, 120)):
        assert int(frame["gas"], 16) == int(frame["gasUsed"], 16) == budget, frame
        assert (frame["type"], frame["from"], frame["to"], frame["input"]) == (
            "STATICCALL", admin, proxy, data(READ)), frame
        assert not frame.get("calls") and frame.get("output", "0x") == "0x", frame
        if gated and budget == 120:
            view(frame, admin, None, TEMP)
        else:
            assert "out of gas" in frame["error"].lower(), frame
    writes = check_call(add, "CALL", admin, proxy, data(ADD), "0x" if gated else result(TEMP+1), not gated)
    if gated:
        assert not writes
    else:
        nested, = writes
        assert not check_call(nested, "DELEGATECALL", proxy, first, data(ADD), result(TEMP+1))
    assert not check_call(change, "CALL", admin, proxy, data(UPGRADE), ok=not gated)
    if gated:
        for frame in (own, read, add, change):
            assert int(frame["gasUsed"], 16) == 120, frame
    view(released, admin, first if gated else second, 1)
    assert not check_call(upgrade, "CALL", admin, proxy, data(UPGRADE))
    view(upgraded, admin, second, 1)
    state(1, 1)
    after, = send(data(ADD), reply=result(11))
    assert not check_call(after, "DELEGATECALL", proxy, second, data(ADD), result(11))
    assert not send(data(UPGRADE), ok=False)
    state(11, 1)
    print(f"wide={wide} gated={gated} reentrant read/write/upgrade admitted={not gated}, preserved 1 -> 11")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        for wide in (False, True):
            for gated in (False, True):
                exercise(rpc, wide=wide, gated=gated)
