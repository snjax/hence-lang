"""Exercise the Open Token → Open Two upgrade on a fresh Anvil Cancun chain."""
import argparse
import json
from pathlib import Path

from erc20 import ABI, CONFIG, SELECTORS
from quota import ADMIN, ALICE, BOB, FIRST, SECOND, PROXY, hexword, tx
from run import MAX, chain, check_gas_schedule, hexfile, intrinsic, isolated, toolchain
from scenario import Case, ZERO

USERS = [ADMIN, ALICE, BOB]
TOKEN = [dict(CONFIG, name="Open Token", symbol="OPN"), dict(CONFIG, name="Open Two", symbol="OP2")]
SUPPLY = TOKEN[0]["supply"]
SWITCH = "d55ec697"
VIEWS = {"name": 95, "symbol": 95, "decimals": 81, "totalSupply": 81,
         "balanceOf": 2273, "allowance": 2366}
LIMIT = 500_000


def interface(rpc):
    methods = {chain.signature(e): rpc.keccak(chain.signature(e).encode())[2:10]
               for e in ABI if e["type"] == "function"}
    assert methods == SELECTORS and rpc.keccak(b"upgrade()")[2:10] == SWITCH
    assert SWITCH not in methods.values()
    selectors = {k.partition("(")[0]: v for k, v in methods.items()}
    assert len(selectors) == 9
    hashes = {e["name"]: rpc.keccak(chain.signature(e).encode())
              for e in ABI if e["type"] in ("error", "event")}
    return dict(selectors, upgrade=SWITCH), chain.Model(TOKEN[0], USERS, PROXY, hashes)


def deploy(rpc, bundle, model):
    plan = json.loads((bundle / "plan.json").read_text())
    assert plan["admin"] == plan["sender"] == ADMIN and plan["nonce"] == 0
    images = [("first", FIRST, 709, 170), ("second", SECOND, 709, 170), ("proxy", PROXY, 123, 24006)]
    for nonce, (role, address, size, cost) in enumerate(images):
        assert plan[role] == address and rpc.call("eth_getTransactionCount", ADMIN, "latest") == hex(nonce)
        init = hexfile(bundle / f"{role}.creation.hex")
        runtime = hexfile(bundle / f"{role}.runtime.hex")
        assert len(runtime) == size and init.endswith(runtime)
        assert len(init) == size + (97 if role == "proxy" else 18)
        # EIP-3860, creation base, init execution and code deposit.
        gas = intrinsic(init) + 32000 + 2 * ((len(init) + 31) // 32) + cost + 200 * size
        assert plan[role + "Gas"] == gas, (role, plan, gas)
        msg = tx(ADMIN, "0x" + init.hex(), None, gas)
        assert rpc.query(dict(msg, value="0x1")) == (False, "0x")
        with isolated(rpc):
            short = rpc.send(dict(msg, gas=hex(gas - 1)))
            assert short["status"] == "0x0" and not short["logs"]
            assert rpc.call("eth_getCode", address, "latest") == "0x"
        receipt = rpc.send(msg)
        assert receipt["status"] == "0x1" and receipt["contractAddress"] == address, (role, receipt)
        assert rpc.call("eth_getCode", address, "latest") == "0x" + runtime.hex()
        logs = [model.event("Transfer", ZERO, ADMIN, SUPPLY)] if role == "proxy" else []
        assert chain.logs(receipt) == logs and int(receipt["gasUsed"], 16) == gas, receipt
        print(f"CREATE {role} {address} {size} bytes {gas} gas")


def history(model, selectors):
    yield from chain.scenarios(USERS, SUPPLY)
    yield Case("setLimit", ADMIN, "approve", (BOB, 101))
    yield Case("sameLimit", ADMIN, "approve", (BOB, 101))
    yield Case("partial", BOB, "transferFrom", (ADMIN, ALICE, 4))
    yield Case("unauthorized", ALICE, "upgrade")
    yield Case("nonpayable", ADMIN, "upgrade", value=1)
    yield Case("shortUpgrade", ADMIN, "invalid", tail=SWITCH[:-2])
    yield Case("nameBefore", ADMIN, "name")
    yield Case("switch", ADMIN, "upgrade")
    assert model.allowances[ADMIN, ALICE] == MAX and model.allowances[ADMIN, BOB] == 97
    for method in ("name", "symbol", "decimals", "totalSupply"):
        yield Case(method, BOB, method)
    yield Case("balance", BOB, "balanceOf", (ALICE,))
    yield Case("infinite", ALICE, "allowance", (ADMIN, ALICE))
    yield Case("finite", ALICE, "allowance", (ADMIN, BOB))
    yield Case("tooMuch", BOB, "transferFrom", (ADMIN, ALICE, 98))
    yield Case("rollback", BOB, "transferFrom", (ADMIN, ZERO, 97))
    yield Case("spend", BOB, "transferFrom", (ADMIN, ALICE, 97))
    yield Case("spendInfinite", ALICE, "transferFrom", (ADMIN, BOB, 9))
    assert model.allowances[ADMIN, ALICE] == MAX and model.allowances[ADMIN, BOB] == 0
    yield Case("repeat", ADMIN, "upgrade")
    yield Case("repeatTrailing", ADMIN, "upgrade", tail="abcd")
    yield Case("unauthorizedRepeat", BOB, "upgrade")
    yield Case("nameAfter", ALICE, "name", tail="aa" * 1024)
    yield Case("invalidRecipient", BOB, "transfer", (ZERO, 1))
    yield Case("insufficient", BOB, "transfer", (ADMIN, MAX))
    # Two cleared slots in one transaction exercise the 20% refund cap.
    yield Case("authorizeDrain", BOB, "approve", (ALICE, 9))
    yield Case("doubleClear", ALICE, "transferFrom", (BOB, ALICE, 9))
    yield Case("settle", ALICE, "transfer", (ADMIN, model.balances[ALICE]))
    yield from chain.validation(USERS, SUPPLY, ABI, selectors)


def static(rpc, case, data, ok, output, before):
    # Only the temporary calling helper changes the eth_call state override.
    # Its STATICCALL reaches the three installed CREATE images unmodified.
    helper = "0x365f5f375f5f365f73" + PROXY[2:] + "620186a0fa5000"
    caller = BOB if case.sender == ALICE else ALICE
    trace = rpc.call("debug_traceCall", tx(caller, data, case.sender), "latest",
                     {"tracer": "callTracer", "stateOverrides": {case.sender: {"code": helper}}})
    frame, = trace["calls"]
    assert frame["type"] == "STATICCALL" and frame["to"] == PROXY and frame["input"] == data
    # A valid finite spend writes the allowance before the move guards.
    # STATICCALL then halts at SSTORE even when a normal call later reverts.
    writes = ok and case.method not in VIEWS
    if case.method == "transferFrom":
        src, _, n = case.args
        writes |= src != ZERO and 0 < n <= before[src, case.sender] < MAX
    expected = (False, "0x") if writes else (ok, output)
    assert (not frame.get("error"), frame.get("output", "0x")) == expected, (case, frame, expected)


def delegate_gas(case, raw, before):
    """Cold transaction. Constants follow Token.Dispatch, Address, From and Move."""
    address = {"balanceOf": 36, "allowance": 45, "approve": 28, "transfer": 28, "transferFrom": 40}
    if case.method == "invalid" or case.value:
        tag = int.from_bytes(raw[:4].ljust(4, b"\0"), "big")
        for signature, selector in SELECTORS.items():
            if tag >> 27 == int(selector, 16) >> 27:
                name = signature.partition("(")[0]
                if name not in address:
                    return 70
                # Non-canonical upper bits reach address checking only after
                # the full selector, payment and argument size checks pass.
                n = signature.count(",") + 1
                dirty = tag == int(selector, 16) and len(raw) >= 4 + 32 * n and not case.value
                return 81 + (address[name] if dirty else 0)
        return 45
    if case.method in VIEWS:
        return VIEWS[case.method]
    if case.method == "approve":
        spender, value = case.args
        if spender == ZERO:
            return 182
        old = before[case.sender, spender]
        return 2068 + (2200 if old == value else 5000 if old else 22100)
    # The two methods share the move block at pc 599. A nonzero delegated
    # transfer has paid for the first two memory words during allowance lookup.
    if case.method == "transferFrom":
        src, dst, n = case.args
        limit = before[src, case.sender]
        if n > limit:
            return 373 + 2100
        if src == ZERO:
            return 202
        prefix = 179 if not n else (312 + 2100 if limit == MAX else 341 + 2100 + 2900)
    else:
        assert case.method == "transfer"
        src, dst, n = (case.sender, *case.args)
        prefix = 141
    if case.method == "transferFrom" and n:
        prefix -= 6
    if dst == ZERO:
        return prefix + 50
    if not n:
        return prefix + 1837
    if before[src] < n:
        return prefix + 178 + 2100
    if src == dst:
        return prefix + 1966 + 2100
    return prefix + 2029 + 2 * 2100 + 2900 + (2900 if before[dst] else 20000)


def forwarding_cost(length):
    # The proxy expands memory once for calldata and again if necessary
    # to accommodate up to 100 bytes of token returndata.
    words = (length + 31) // 32
    size = max(4, words)
    return 36 + 3 + 3 * words + 14 + 2100 + 14 + 2 + 2600 + 3 * size + size**2 // 512


def billing(case, data, version, ok, before, after):
    raw = bytes.fromhex(data[2:])
    base = intrinsic(raw)
    if case.method == "upgrade":
        fee = 68 + (2200 if version else 22100) if ok else 65
        return base, fee, 0, 0
    outer = forwarding_cost(len(raw)) + (20 if ok else 21)
    used = delegate_gas(case, raw, before)
    # Each committed key in this sample changes at most once per transaction.
    cleared = sum(old != 0 and after[key] == 0 for key, old in before.items())
    refund = min(4800 * cleared, (base + outer + used) // 5)
    return base, outer, used, refund


def check_trace(trace, data, version, ok, output, base, used):
    assert (not trace.get("error"), trace.get("output", "0x")) == (ok, output), trace
    if data.startswith("0x" + SWITCH):
        assert not trace.get("calls")
        return
    child, = trace["calls"]
    assert child["type"] == "DELEGATECALL" and child["from"] == PROXY
    assert child["to"] == (FIRST, SECOND)[version] and child.get("input", "0x") == data
    assert not child.get("calls") and (not child.get("error"), child.get("output", "0x")) == (ok, output)
    budget = LIMIT - base - forwarding_cost(len(bytes.fromhex(data[2:])))
    assert int(child["gas"], 16) == budget - budget // 64, child
    assert int(child["gasUsed"], 16) == used, (child, used)


def check_limit(rpc, msg, case, version, base, outer, used, output):
    if case.method == "upgrade":
        # A repeated SSTORE must pass EIP-2200's gasleft > 2300 guard.
        threshold = base + (68 + 2301 if version else outer)
    else:
        # The minimum remaining budget must pay for both the EIP-150
        # allowance to the child and the final 20 gas in the caller.
        threshold = base + outer - 20 + used + max(20, (used - 1) // 63)
    for gas in (threshold - 1, threshold):
        trace = rpc.call("debug_traceCall", dict(msg, gas=hex(gas)), "latest", {"tracer": "callTracer"})
        expected = (True, output) if gas == threshold else (False, "0x")
        assert (not trace.get("error"), trace.get("output", "0x")) == expected, (case, gas, trace)
    return threshold


def exercise(rpc, bundle):
    selectors, model = interface(rpc)
    deploy(rpc, bundle, model)
    keys = chain.slots(rpc, model)
    all_slots = [hexword(MAX), *keys[0].values(), *keys[1].values()]
    assert len(set(all_slots)) == len(all_slots) == 21
    version = 0
    rows = ["version\tcase\tsuccess\tintrinsic\tproxy\tdelegate\trefund\treceipt\tminimum"]

    def check(label):
        model.snapshot()
        chain.check_state(rpc, model, selectors, keys, label)
        rpc.check([("eth_getStorageAt", [PROXY, hexword(MAX), "latest"], hexword(version))] +
                  [("eth_getStorageAt", [addr, key, "latest"], hexword(0))
                   for addr in (FIRST, SECOND) for key in all_slots], label)

    check("creation")
    for case in history(model, selectors):
        data = case.encode(selectors)
        before = model.balances | model.allowances
        if case.method == "upgrade":
            ok, output, logs = case.sender == ADMIN and case.value == 0, "0x", []
        else:
            ok, output, logs = model.step(case)
        msg = dict(tx(case.sender, data, gas=LIMIT), value=hex(case.value))
        assert rpc.query(msg) == (ok, output), (case, ok, output)
        if case.sender == ZERO:
            continue  # eth_call only, no transaction sender at address zero.
        if not case.value:
            static(rpc, case, data, ok, output, before)
        base, outer, used, refund = billing(case, data, version, ok, before, model.balances | model.allowances)
        minimum = check_limit(rpc, msg, case, version, base, outer, used, output) if ok else "-"
        receipt = rpc.send(msg)
        assert receipt["status"] == hex(int(ok)) and chain.logs(receipt) == logs, (case, receipt)
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        check_trace(trace, data, version, ok, output, base, used)
        actual = int(receipt["gasUsed"], 16)
        assert actual == base + outer + used - refund, (case, trace, base, outer, used, refund, actual)
        rows.append(f"{version + 1}\t{case.label}\t{int(ok)}\t{base}\t{outer}\t{used}\t{refund}\t{actual}\t{minimum}")
        if ok and case.method == "upgrade":
            version = 1
            model.cfg = TOKEN[version]
        check(case.label)
    assert version == 1
    return "\n".join(rows) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--output", type=Path)
    action.add_argument("--check", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        table = exercise(rpc, args.bundle)
    if args.output:
        args.output.write_text(table)
    elif args.check:
        assert args.check.read_text() == table, f"Unexpected gas or behavior in {args.check}"
    else:
        print(table, end="")
    print(f"OK {len(table.splitlines()) - 1} mined calls")


if __name__ == "__main__":
    main()
