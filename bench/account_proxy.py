"""Test CREATE and delegate execution for SumAccount, CheckedAccount and their proxy."""
import argparse
import json
from pathlib import Path
import sys

from quota import ADMIN, ALICE, BOB, PROXY, FIRST, SECOND, tx, hexword
from run import MAX, chain, check_gas_schedule, toolchain

ROOT = toolchain.ROOT
sys.path.insert(0, str(ROOT / "scripts"))
import account_proxy
from account_upgrade import Input

READ = "0xa087a87e"
WRITE = "0x82ab890a"
SWITCH = "0xd55ec697"


def sample():
    first, second = (Input.read(ROOT / f"examples/accounts/{name}Account.hence")
                     for name in ("Sum", "Checked"))
    plan = account_proxy.Config.derive(int(ADMIN, 16))
    return account_proxy.manifest(plan, first, second)


def deploy(rpc, files):
    plan = json.loads(files["plan.json"])
    assert plan["sender"] == plan["admin"] == ADMIN
    places = [FIRST, SECOND, PROXY]
    for i, item in enumerate(plan["transactions"]):
        addr, name, gas = item["address"], item["role"], item["gas"]
        assert addr == places[i] and item["nonce"] == i
        init = "0x" + files[name + ".creation.hex"].strip()
        message = tx(ADMIN, init, None, gas)
        assert rpc.query(dict(message, value="0x1")) == (False, "0x")
        receipt = rpc.send(message)
        assert receipt["status"] == "0x1" and receipt["contractAddress"] == addr and not receipt["logs"]
        assert rpc.call("eth_getCode", addr, "latest") == "0x" + files[name + ".runtime.hex"].strip()
        assert int(receipt["gasUsed"], 16) == gas, (receipt, gas)
        print(f"CREATE {name} {addr} {gas}")


def static(rpc, sender, data, ok, output):
    helper = "0x365f5f375f5f365f73" + PROXY[2:] + "620186a0fa5000"
    # A real STATICCALL under an eth_call-only helper at the chosen sender.
    trace = rpc.call("debug_traceCall", tx(ALICE if sender != ALICE else BOB, data, sender),
                     "latest", {"tracer": "callTracer", "stateOverrides": {sender: {"code": helper}}})
    frame, = trace["calls"]
    assert frame["type"] == "STATICCALL" and frame["to"] == PROXY
    assert (not frame.get("error")) == ok and frame.get("output", "0x") == output, frame


def supply(rpc, version, totals):
    slots = {MAX: version, **{int(k, 16): v for k, v in totals.items()}}
    checks = [("eth_getStorageAt", [target, hexword(key), "latest"],
               hexword(value if target == PROXY else 0))
              for target in (FIRST, SECOND, PROXY) for key, value in slots.items()]
    rpc.check(checks, "version and user slots")


def calls(rpc):
    version = 0
    totals = dict.fromkeys((ALICE, BOB, ADMIN), 0)
    supply(rpc, version, totals)
    cases = []

    def request(name, sender, data, ok, result="0x", value=0, new=None):
        nonlocal version
        switch = data.startswith(SWITCH)
        read = data.startswith(READ) and ok
        static(rpc, sender, data, read, result if read else "0x")
        message = dict(tx(sender, data), value=hex(value))
        assert rpc.query(message) == (ok, result), name
        receipt = rpc.send(message)
        assert receipt["status"] == hex(int(ok)) and not receipt["logs"], (name, receipt)
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == result
        if switch:
            assert not trace.get("calls")
            if ok:
                version = 1
        else:
            child, = trace["calls"]
            assert child["from"] == PROXY and child["type"] == "DELEGATECALL"
            assert child["to"] == [FIRST, SECOND][version] and child.get("input", "0x") == data
            assert child.get("output", "0x") == result and not child.get("calls")
        if new is not None:
            totals[sender] = new
        supply(rpc, version, totals)
        cases.append((name, version, int(receipt["gasUsed"], 16)))
        print(*cases[-1])

    def write(name, sender, n, suffix=""):
        total = totals[sender] + n
        request(name, sender, WRITE + hexword(n)[2:] + suffix, total <= MAX,
                hexword(total) if total <= MAX else "0x", new=total if total <= MAX else None)

    def read(name, sender, owner):
        request(name, sender, READ + hexword(int(owner, 16))[2:], True, hexword(totals[owner]))

    read("fresh", ALICE, BOB)
    write("deposit", ALICE, 43, "abcd")
    write("max", BOB, MAX)
    write("overflow", BOB, 1)
    request("unauthorized", BOB, SWITCH, False)
    request("nonpayable", ADMIN, SWITCH, False, value=1)
    request("short", ADMIN, SWITCH[:-2], False)
    request("empty", ADMIN, "0x", False)
    request("padding", ADMIN, READ + hexword(2**160)[2:], False)
    request("shortArg", ADMIN, WRITE + "00" * 31, False)
    request("unknown", ADMIN, "0xaabbccdd", False)
    request("payment", ALICE, WRITE + hexword(7)[2:], False, value=1)
    read("before", BOB, ALICE)
    request("upgrade", ADMIN, SWITCH + "abcd", True)
    read("preserved", BOB, ALICE)
    read("preservedMax", ALICE, BOB)
    write("overflowAfter", BOB, 1)
    write("increment", ALICE, 7)
    write("separateAdmin", ADMIN, 9)
    request("repeat", ADMIN, SWITCH, True)
    request("unauthorizedRepeat", BOB, SWITCH, False)
    read("after", ADMIN, ALICE)
    read("adminState", ALICE, ADMIN)
    assert version == 1 and totals == {ALICE: 50, BOB: MAX, ADMIN: 9}
    return cases


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bundle", type=Path, help="compare all transaction files to a replayed bundle")
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O")
    files = sample()
    if args.bundle:
        for name, text in files.items():
            if (args.bundle / name).read_bytes() != text.encode():
                raise SystemExit("Different bundle file: " + name)
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        deploy(rpc, files)
        cases = calls(rpc)
    print(f"{len(cases)} transactions and {len(cases)} matching static probes checked")


if __name__ == "__main__":
    main()
