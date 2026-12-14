"""Execute the flash profile against a local Cancun EVM and the token image."""
import sys

from run import intrinsic
from v1 import A, BACKEND, POOL, Chain, chain, check_gas_schedule, hexfile, words
import toolchain

sys.path.insert(0, str(BACKEND))
from generate import Image, OPS


BORROWER = f"0x{20:040x}"


def borrower(contract, payment, accepted=1):
    """Small test borrower. Check both arguments, authorize payment and repay."""
    image = Image()
    emit = image.emit
    OPS.setdefault("STATICCALL", 0xfa)
    emit(f"0 LOAD 224 SHR {contract.ids['onFlash']} XOR @bad JUMPI")
    emit("4 LOAD 30 XOR 36 LOAD 1 XOR OR @bad JUMPI")
    # The configured callback policy denies reads until after settlement.
    emit(f"{contract.ids['feesPaid']} 0 STORE 32 0 4 28 256 GAS STATICCALL @bad JUMPI")
    if payment:
        emit(f"{contract.ids['approve']} 0 STORE 256 32 STORE {payment} 64 STORE")
        emit("32 0 68 28 0 30 GAS CALL ISZERO @bad JUMPI")
        # Make two successive callbacks to check restoration of the phase.
        for n in [payment // 2, payment - payment // 2]:
            emit(f"{contract.ids['repay']} 0 STORE {n} 32 STORE")
            emit("32 0 36 28 0 256 GAS CALL ISZERO @bad JUMPI")
            emit("32 RETURNDATASIZE XOR 0 MLOAD 1 XOR OR @bad JUMPI")
    emit(f"{accepted} 0 STORE 32 0 RETURN bad: DEST 0 0 REVERT")
    return "0x" + image.link().hex()


def check(rpc):
    c = Chain(rpc)
    for sig in ["feesPaid()", "loan(address,uint256)", "repay(uint256)",
                "onFlash(uint256,uint256)", "Underpaid(uint256,uint256)"]:
        c.ids[sig.split("(")[0]] = rpc.keccak(sig.encode())[:10]
    c.events["Settled"] = rpc.keccak(b"Settled(address,uint256,uint256)")
    init, runtime = [hexfile(BACKEND / f"flash.{suffix}.hex") for suffix in ("creation", "runtime")]
    c.deploy(init, runtime)
    rpc.call("anvil_setCode", POOL, "0x" + runtime.hex())
    c.tokens(POOL, [A])
    c.call(A, "transfer", POOL, 100, reply=words(1))
    c.call(A, "transfer", BORROWER, 5, reply=words(1))
    c.call(POOL, "repay", 1, success=False)
    c.call(POOL, "loan", BORROWER, 0, success=False)
    c.call(POOL, "loan", BORROWER, 101, success=False)
    for payment, accepted, reply in [(30, 1, c.data("Underpaid", 100, 101)),
                                     (31, 0, "0x"), (31, 2, "0x"), (31, 1, words(1))]:
        rpc.call("anvil_setCode", BORROWER, borrower(c, payment, accepted))
        success = payment == 31 and accepted == 1
        receipt, calls = c.call(POOL, "loan", BORROWER, 30, success=success, reply=reply)
        assert calls[2]["to"] == BORROWER and calls[2]["input"] == c.data("onFlash", 30, 1)
        visits = calls[2]["calls"]
        assert visits[0]["type"] == "STATICCALL" and "error" in visits[0]
        assert [v["input"] for v in visits[2:]] == [
            c.data("repay", payment // 2), c.data("repay", payment - payment // 2)]
        c.views([(POOL, "feesPaid", [], int(success)),
                 (A, "balanceOf", [POOL], 100 + int(success)),
                 (A, "balanceOf", [BORROWER], 5 - int(success))])
        if success:
            assert chain.logs(receipt)[-1] == c.event(POOL, "Settled", [BORROWER], 30, 1)
        else:
            assert not receipt["logs"]
    # Install the proof's pre-approved borrower. Failure of the second
    # repayment rolls back the first payment and its allowance decrement.
    helper = Image()
    helper.emit(f"{c.ids['approve']} 0 STORE 256 32 STORE 31 64 STORE")
    helper.emit("32 0 68 28 0 30 GAS CALL ISZERO @bad JUMPI 32 0 RETURN bad: DEST 0 0 REVERT")
    rpc.call("anvil_setCode", BORROWER, "0x" + helper.link().hex())
    c.call(BORROWER, "approve", POOL, 31, reply=words(1))
    client_init, client = [hexfile(BACKEND / f"flash_client.{part}.hex")
                           for part in ("creation", "runtime")]
    c.deploy(client_init, client)
    rpc.call("anvil_setCode", BORROWER, "0x" + client.hex())
    c.call(BORROWER, "onFlash", 30, 1, success=False)
    # Malformed callbacks must stop before the first external read even
    # with the authorized lender as caller. Exercise both ends of the
    # length check, including Solidity-compatible trailing bytes.
    valid = c.data("onFlash", 30, 1)
    rpc.call("anvil_setBalance", POOL, "0x1")
    for data, value in [("0x", 0), (valid[:-2], 0),
                        ("0x00000000" + valid[10:], 0), (valid, 1), (valid + "ff", 0)]:
        tx = c.tx(BORROWER, data, value)
        tx["from"] = POOL
        trace = rpc.call("debug_traceCall", tx, "latest", {"tracer": "callTracer"})
        if data == valid + "ff":
            assert trace["calls"][0]["type"] == "STATICCALL"
        else:
            assert trace.get("error") and not trace.get("calls")
    failed, calls = c.call(POOL, "loan", BORROWER, 31, success=False)
    assert not failed["logs"]
    assert ["error" in visit for visit in calls[2]["calls"]] == [True, False, True]
    c.views([(A, "balanceOf", [POOL], 101), (A, "balanceOf", [BORROWER], 4),
             (A, "allowance", [BORROWER, POOL], 31)])
    # Exercise the exact sufficient execution budget in Flash.Client.progress.
    data = c.data("loan", BORROWER, 30)
    cap = 165_000 + intrinsic(bytes.fromhex(data[2:]))
    assert rpc.query(dict(c.tx(POOL, data), gas=hex(cap))) == (True, words(1))
    receipt, calls = c.call(POOL, "loan", BORROWER, 30, reply=words(1))
    assert int(receipt["gasUsed"], 16) <= cap
    probe, principal, fee = calls[2]["calls"]
    assert probe["type"] == "STATICCALL" and probe["input"] == c.data("feesPaid")
    assert "error" in probe and not probe.get("output")
    for visit, amount in [(principal, 30), (fee, 1)]:
        assert visit["input"] == c.data("repay", amount) and visit["output"] == words(1)
        assert visit["calls"][0]["input"] == c.data("transferFrom", BORROWER, POOL, amount)
    c.views([(POOL, "feesPaid", [], 2), (A, "balanceOf", [POOL], 102),
             (A, "balanceOf", [BORROWER], 3), (A, "allowance", [BORROWER, POOL], 0)])
    assert chain.logs(receipt)[-1] == c.event(POOL, "Settled", [BORROWER], 30, 1)
    print("Flash loan with verified client image, two repayments, denied read, typed error, rollback and event checked.")


if __name__ == "__main__":
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc)
