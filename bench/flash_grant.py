"""Replay Flash.Anvil.scenario with a real CREATE and a separate fixed-address simulation."""
import json
import subprocess

import toolchain
from run import intrinsic
from v1 import A, POOL, SUPPLY, Chain, amount, chain, check_gas_schedule, words

FIXED = f"0x{20:040x}"


def images():
    """Read bytecode and actual CREATE transaction inputs from Lean."""
    module = "FormalEVM.Flash.AnvilHistory"
    subprocess.run(["lake", "build", module], cwd=toolchain.ROOT, check=True)
    program = f"""import {module}
open FormalEVM
#eval IO.println (toString ([Flash.init, Flash.code, Token.init, Token.code,
  Flash.Grant.init, Flash.Client.code, EVM.write 20 Flash.Anvil.sender.val,
  EVM.write 20 (Flash.Anvil.third Flash.Anvil.sender).val].map (List.map UInt8.toNat)))
#eval IO.println (toString (Flash.Anvil.script.map fun i =>
  let f := i.frame
  [f.sender.val, f.owner.val, f.codeAt.val, f.value, f.readOnly.toNat, f.gas]
    ++ f.data.map UInt8.toNat))
"""
    raw = subprocess.check_output(["lake", "env", "lean", "--stdin"], input=program,
                                  text=True, cwd=toolchain.ROOT)
    binaries, frames = map(json.loads, raw.splitlines())
    assert len(frames) == 6
    return tuple(map(bytes, binaries)), frames


def deploy(c, image, runtime, gas, limit):
    tx = dict(c.tx(None, "0x" + image.hex()), gas=hex(limit))
    rc = c.rpc.send(tx)
    assert rc["status"] == "0x1" and amount(rc) == gas, rc
    addr = rc["contractAddress"]
    assert c.rpc.call("eth_getCode", addr, "latest") == "0x" + runtime.hex()
    return addr, rc


def fixed_sites(c, lender, pool, mint, token):
    """Check real creations, then place the two dependencies at their fixed sites."""
    _, created = deploy(c, lender, pool, 157073, 157073)
    assert not created["logs"]
    source, issued = deploy(c, mint, token, 231713, 231713)
    assert chain.logs(issued) == [c.event(source, "Transfer", [0, c.owner], SUPPLY)]
    key = c.rpc.keccak(bytes.fromhex(words(c.owner, 0)[2:]))
    balance = c.rpc.call("eth_getStorageAt", source, key, "latest")
    assert balance == words(SUPPLY)
    for address, runtime in [(POOL, pool), (A, token)]:
        c.install(address, runtime)
        c.rpc.call("anvil_setNonce", address, "0x1")
    c.rpc.call("anvil_setStorageAt", A, key, balance)
    c.views([(A, "balanceOf", [c.owner], SUPPLY), (POOL, "feesPaid", [], 0)])


def approved(c, addr, trace, runtime):
    assert trace["output"] == "0x" + runtime.hex()
    payment, = trace["calls"]
    assert (payment["type"], payment["from"], payment["to"]) == ("CALL", addr, A)
    assert payment["input"] == c.data("approve", POOL, 31)
    assert payment["output"] == words(1)
    assert int(payment["gas"], 16) == 30000 and amount(payment) == 24168
    assert chain.logs(payment) == [c.event(A, "Approval", [addr, POOL], 31)]


def actual(c, init, runtime):
    addr, rc = deploy(c, init, runtime, 107019, 55736 + 60000)
    trace = c.rpc.call("debug_traceTransaction", rc["transactionHash"],
                       {"tracer": "callTracer", "tracerConfig": {"withLog": True}})
    assert trace["type"] == "CREATE" and addr == trace["to"]
    approved(c, addr, trace, runtime)
    assert chain.logs(rc) == [c.event(A, "Approval", [addr, POOL], 31)]
    print(f"CREATE borrower {addr}, gas {amount(rc)}")
    return addr


def simulated(c, init, runtime):
    """Replay init at 20, then commit its returned code and only its token delta.

    This local debug call is a CALL frame with a code override. The init uses
    neither introspection nor calldata. No code lives at 20 before publication.
    """
    rpc = c.rpc
    tx = dict(c.tx(FIXED, "0x"), gas=hex(21000 + 60000))
    overrides = {FIXED: {"nonce": "0x1", "code": "0x" + init.hex()}}

    def trace(name, **config):
        opts = {"tracer": name, "tracerConfig": config, "stateOverrides": overrides}
        return rpc.call("debug_traceCall", tx, "latest", opts)

    result = trace("callTracer", withLog=True)
    approved(c, FIXED, result, runtime)
    assert amount(result) - 21000 == 60000 - 33117
    delta = trace("prestateTracer", diffMode=True)["post"]
    root = rpc.keccak(bytes.fromhex(words(FIXED, 1)[2:]))
    slot = rpc.keccak(bytes.fromhex(words(POOL, root)[2:]))
    assert set(delta) <= {c.owner, A} and delta[A] == {"storage": {slot: words(31)}}
    assert rpc.call("eth_getCode", FIXED, "latest") == "0x"
    assert rpc.call("eth_getStorageAt", A, slot, "latest") == words(0)
    rpc.call("anvil_setStorageAt", A, slot, delta[A]["storage"][slot])
    c.install(FIXED, bytes.fromhex(result["output"][2:]))
    rpc.call("anvil_setNonce", FIXED, "0x1")
    print(f"Simulated init at {FIXED}, execution gas {amount(result) - 21000}")
    return FIXED


def replay(rpc, raw, frames, create):
    c = Chain(rpc)
    for sig in ["feesPaid()", "loan(address,uint256)", "onFlash(uint256,uint256)", "repay(uint256)"]:
        c.ids[sig.split("(")[0]] = rpc.keccak(sig.encode())[:10]
    for sig in ["Approval(address,address,uint256)", "Settled(address,uint256,uint256)"]:
        c.events[sig.split("(")[0]] = rpc.keccak(sig.encode())
    assert c.owner == "0x" + raw[6].hex()
    fixed_sites(c, *raw[:4])
    assert rpc.call("eth_getTransactionCount", c.owner, "latest") == "0x2"
    addr = create(c, *raw[4:6])
    if create is actual:
        assert addr == "0x" + raw[7].hex()
    c.views([(A, "allowance", [addr, POOL], 31)])

    def send(index, target, data):
        sender, owner, code, value, static, gas, *payload = frames[index]
        assert [sender, owner, code, value, static] == [int(c.owner, 16), int(target, 16),
                                                        int(target, 16), 0, 0]
        packet = bytes.fromhex(data[2:])
        if create is simulated and index > 0:
            # After the first transfer, only the ABI recipient changes.
            assert bytes(payload[4:36]) == raw[7].rjust(32, b"\x00")
            payload[4:36] = bytes.fromhex(words(FIXED)[2:])
        assert bytes(payload) == packet
        tx = dict(c.tx(target, data), gas=hex(gas + intrinsic(packet)))
        return rpc.send(tx)

    for i, (target, n) in enumerate([(POOL, 100), (addr, 5)]):
        receipt = send(i, A, c.data("transfer", target, n))
        assert receipt["status"] == "0x1"
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace["output"] == words(1) and not trace.get("error")
        assert chain.logs(receipt) == [c.event(A, "Transfer", [c.owner, target], n)]
    c.views([(A, "balanceOf", [POOL], 100), (A, "balanceOf", [addr], 5)])
    attempts = [(31, False, 31, 0), (10, True, 20, 1), (19, True, 0, 2), (1, False, 0, 2)]
    for i, (n, ok, allowance, fees) in enumerate(attempts, start=2):
        receipt = send(i, POOL, c.data("loan", addr, n))
        assert receipt["status"] == hex(int(ok))
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == (words(1) if ok else "0x")
        assert trace.get("error") == (None if ok else "execution reverted")
        hook = trace["calls"][2]
        assert hook["to"] == addr and hook["input"] == c.data("onFlash", n, 1)
        probe, *payments = hook["calls"]
        assert probe["type"] == "STATICCALL" and probe["input"] == c.data("feesPaid")
        assert "error" in probe and not probe.get("output")
        assert len(payments) == (1 if n == 1 else 2)
        for i, visit in enumerate(payments):
            value = 1 if i else n
            assert visit["input"] == c.data("repay", value)
            pull, = visit["calls"]
            assert pull["to"] == A and pull["input"] == c.data("transferFrom", addr, POOL, value)
            assert ("error" in pull) == (not ok and i + 1 == len(payments))
        assert chain.logs(receipt) == ([
            c.event(A, "Transfer", [POOL, addr], n),
            c.event(A, "Transfer", [addr, POOL], n),
            c.event(A, "Transfer", [addr, POOL], 1),
            c.event(POOL, "Settled", [addr], n, 1),
        ] if ok else [])
        c.views([(A, "allowance", [addr, POOL], allowance), (A, "balanceOf", [POOL], 100 + fees),
                 (A, "balanceOf", [addr], 5 - fees), (POOL, "feesPaid", [], fees)])
        print(f"loan {n}, {'settled' if ok else 'reverted'}, gas {amount(receipt)}, "
              f"fees {fees}, allowance {allowance}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    toolchain.activate()
    raw, frames = images()
    for create in (actual, simulated):
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            replay(rpc, raw, frames, create)
