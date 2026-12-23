"""Replay the linked Flash package, then observe lock lifetime on that lender."""
import json
import os

import flash
import flash_create
from flash import Image
from run import isolated, toolchain
from v1 import chain, check_gas_schedule, words

# Test code only. The three contracts deployed by CREATE keep their exact bytes.
HOST, RELAY, CLIENT = [f"0x{n:040x}" for n in (21, 22, 23)]


def install_observers(c):
    # Run a loan and read the lender in one transaction. Reading in another
    # transaction would miss a stale transient lock on a successful exit.
    host = Image()
    host.emit(f"0 LOAD 0 STORE 32 LOAD 32 STORE 64 LOAD 64 STORE 0 0 SIZE 0 0 {c.lender} GAS CALL")
    host.emit(f"{c.ids['feesPaid']} 0 STORE 32 32 4 28 {c.lender} GAS STATICCALL ISZERO @bad JUMPI")
    host.emit("0 STORE 64 0 RETURN bad: DEST 0 0 REVERT")
    c.install(HOST, host.link())
    # An indirect repay has the same payload as a permitted one but a different caller.
    relay = Image()
    relay.emit(f"0 LOAD 0 STORE 32 LOAD 32 STORE 0 0 SIZE 0 0 {c.lender} GAS CALL 0 STORE 32 0 RETURN")
    c.install(RELAY, relay.link())


def client(c, grant, payment, accepted):
    image = Image()
    emit = image.emit
    for method, size, op in [("feesPaid", 4, "CALL"), ("feesPaid", 4, "STATICCALL"),
                             ("loan", 68, "CALL"), ("repay", 36, "STATICCALL")]:
        emit(f"{c.ids[method]} 0 STORE {CLIENT if method == 'loan' else 1} 32 STORE 1 64 STORE")
        value = "0" if op == "CALL" else ""
        emit(f"0 0 {size} 28 {value} {c.lender} 30000 {op} @bad JUMPI")
    emit(f"{c.ids['repay']} 0 STORE 1 32 STORE")
    emit(f"32 0 36 28 0 {RELAY} GAS CALL ISZERO @bad JUMPI 0 MLOAD @bad JUMPI")
    emit(f"{c.ids['approve']} 0 STORE {c.lender} 32 STORE {grant} 64 STORE")
    emit(f"32 0 68 28 0 {c.asset} GAS CALL ISZERO @bad JUMPI")
    for n in (1, payment - 1):
        emit(f"{c.ids['repay']} 0 STORE {n} 32 STORE")
        emit(f"32 0 36 28 0 {c.lender} GAS CALL ISZERO @bad JUMPI")
    emit(f"{accepted} 0 STORE 32 0 RETURN bad: DEST 0 0 REVERT")
    return image.link()


def check_window(c, visits, payment, funded):
    read, static, nested, write, relay, approve, first, second = visits
    indirect, = relay["calls"]
    assert relay["to"] == RELAY and relay["output"] == words(0)
    for visit, name, args in [(read, "feesPaid", []), (static, "feesPaid", []),
                              (nested, "loan", [CLIENT, 1]), (write, "repay", [1]),
                              (indirect, "repay", [1])]:
        assert visit["input"] == c.data(name, *args) and visit["to"] == c.lender
        assert visit["from"] == (RELAY if visit is indirect else CLIENT)
        assert visit["type"] == ("STATICCALL" if visit is static or visit is write else "CALL")
        assert visit["error"] == ("StateChangeDuringStaticCall" if visit is write else "execution reverted")
        assert not visit.get("output") and not visit.get("calls")
    assert approve["to"] == c.asset and approve["output"] == words(1)
    for visit, n, ok in [(first, 1, True), (second, payment - 1, funded)]:
        assert visit["to"] == c.lender and visit["from"] == CLIENT
        assert visit["input"] == c.data("repay", n) and ("error" not in visit) == ok
        pull, = visit["calls"]
        assert pull["input"] == c.data("transferFrom", CLIENT, c.lender, n)
        assert pull["to"] == c.asset and ("error" not in pull) == ok


def exits(c, cash, fees):
    install_observers(c)
    c.provision(CLIENT, 5)
    for amount, grant, payment, accepted, reply in [
            (0, 0, 0, 0, "0x"), (cash + 1, 0, 0, 0, "0x"),
            (30, 1, 31, 1, "0x"), (30, 31, 31, 0, "0x"), (30, 31, 31, 2, "0x"),
            (30, 30, 30, 1, c.data("Underpaid", cash, cash + 1)),
            (30, 31, 31, 1, words(1))]:
        if payment:
            c.install(CLIENT, client(c, grant, payment, accepted))
        ok = reply == words(1)
        receipt, (loan, read) = c.call(HOST, "loan", CLIENT, amount, reply=words(int(ok), fees + ok))
        assert loan["to"] == c.lender and loan["input"] == c.data("loan", CLIENT, amount)
        assert loan.get("output", "0x") == reply
        assert loan.get("error") == (None if ok else "execution reverted")
        assert read["type"] == "STATICCALL" and read["to"] == c.lender and "error" not in read
        assert read["input"] == c.data("feesPaid") and read["output"] == words(fees + ok)
        if payment:
            hook = loan["calls"][2]
            assert hook["to"] == CLIENT and hook["input"] == c.data("onFlash", amount, 1)
            funded = grant >= payment
            assert hook.get("error") == (None if funded else "execution reverted")
            assert hook.get("output", "0x") == (words(accepted) if funded else "0x")
            check_window(c, hook["calls"], payment, funded)
        if ok:
            assert chain.logs(receipt)[-1] == c.event(c.lender, "Settled", [CLIENT], amount, 1)
        else:
            assert not receipt["logs"]
        c.state(CLIENT, cash + ok, 5 - ok, 0, fees + ok)
    print("Checked caller, nested loan, static repayment, both reads and same-transaction unlock on seven exits.")


def check(case, files):
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        with isolated(rpc):
            flash.check(rpc)
        flash_create.replay(rpc, case, files)
        final = json.loads(files["scenario.json"])["receipts"][-1]
        exits(flash_create.Local(rpc), final["pool"], final["fees"])
