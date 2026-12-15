"""Compare the shipped Fixed Schedule and two reference languages at fixed block times."""
import argparse
import json
import sys
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory

from fixed_profile import RESULTS, calls, canonical, digest, package, references, summary
from inventory import raw
from run import MAX, chain, check_gas_schedule, execute, isolated, toolchain, word


# This Anvil launcher fixes the genesis time and supports opcode tracing.
sys.path.insert(0, str(toolchain.ROOT))
from experiment.curve.bench import anvil


NAME = "Schedule"
# Use the same timestamps on every run. Calldata zero bytes affect intrinsic gas.
START = 1_800_000_000
SIGNATURES = ("current()", "schedule(uint256,uint256)", "freeze()")


def normalize(abi):
    ctor, = [entry for entry in abi if entry["type"] == "constructor"]
    assert ctor["stateMutability"] == "nonpayable" and not ctor.get("outputs")
    assert [p["type"] for p in ctor["inputs"]] == ["uint256"]
    return canonical([entry for entry in abi if entry != ctor])


def history(rpc, ids, owner, rate, overflow=False):
    """Expected state and observations from independent integer arithmetic."""
    tags = {sig.split("(")[0]: bytes.fromhex(value) for sig, value in ids.items()}
    scheduled = rpc.keccak(b"Scheduled(uint256,uint256,uint256,uint256)")
    frozen = rpc.keccak(b"Frozen(uint256,uint256)")
    initial = [int(owner, 16), rate, rate, 0, 0]
    state = initial.copy()
    cases = {}

    def call(offset, label, *args, sender=0, value=0, truncate=False):
        method = label.split(".")[0]
        data = tags[method] + b"".join(map(word, args))
        t = START + offset
        _, a, b, start, end = state
        price, ok = b, True
        if t < end:
            product = abs(b - a) * (t - start)
            ok = product <= MAX
            step = product // (end - start)
            price = a + step if b >= a else a - step
        ok = ok and not value and not truncate
        output, logs = "0x", []
        if method == "current":
            if ok:
                output = raw(price)
        else:
            ok = ok and sender == 0
            if method == "schedule":
                target, deadline = args
                ok = ok and 0 < target < 10000 and deadline >= t + 3600
                topic, fields = scheduled, [price, target, t, deadline]
            else:
                assert method == "freeze"
                target, deadline = price, t
                topic, fields = frozen, [price, t]
            if ok:
                state[1:] = [price, target, t, deadline]
                logs = [dict(topics=[topic], data="0x" + b"".join(map(word, fields)).hex())]
        assert label not in cases
        cases[label] = dict(time=t, input="0x" + (data[:-1] if truncate else data).hex(),
                            mode="view" if method == "current" else "update", sender=sender,
                            status=ok, output=output, logs=logs, state=state.copy(), value=value)

    if overflow:
        call(1, "schedule.max", 1, START+3601)
        call(2, "current.large")
        call(3, "current.overflow")
        call(4, "freeze.overflow")
        call(5, "schedule.overflow", 10, START+7200)
        call(3601, "current.recovered")
        assert [c["status"] for c in cases.values()] == [True, True, False, False, False, True]
    else:
        call(1, "current.initial")
        call(2, "schedule.unauthorized", 800, START+7200, sender=1)
        call(3, "schedule.short", 800, START+7200, truncate=True)
        call(4, "schedule.tooSoon", 800, START+3603)
        call(5, "schedule.zero", 0, START+7200)
        call(6, "schedule.limit", 10000, START+7200)
        call(7, "current.value", value=1)
        call(10, "schedule.rise", 800, START+3610)
        call(1810, "current.rise", sender=1)
        call(1811, "freeze.unauthorized", sender=1)
        call(1820, "schedule.redirect", 7, START+5420)
        call(3020, "current.fall")
        call(3021, "freeze.midway")
        call(3022, "current.frozen")
        call(3030, "schedule.resume", 9999, START+6630)
        call(6629, "current.before")
        call(6630, "current.deadline")
        call(6631, "freeze.expired")
    return initial, cases


def replay(rpc, users, init, runtime, initial, cases, policy):
    """Measure mined transactions. eth_call at the preceding block has a different time."""
    base = {"from": users[0], "gas": hex(2_000_000)}
    deploy = dict(base, data="0x" + (init + word(initial[1])).hex())
    bad = execute(rpc, dict(deploy, value="0x1"), (False, "0x"))
    good = execute(rpc, deploy, (True, "0x" + runtime.hex()))
    address = good["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == "0x" + runtime.hex()

    def check_slots(state, label):
        checks = [("eth_getStorageAt", [address, raw(i), "latest"], raw(v)) for i, v in enumerate(state)]
        rpc.check(checks + [("eth_getBalance", [address, "latest"], "0x0")], label)

    check_slots(initial, "constructor")
    gas, transient, reads = {}, {}, {}
    for label, case in cases.items():
        rpc.call("evm_setNextBlockTimestamp", case["time"])
        tx = dict(base, to=address, data=case["input"], value=hex(case["value"]))
        tx["from"] = users[case["sender"]]
        receipt = rpc.send(tx)
        block = rpc.call("eth_getBlockByHash", receipt["blockHash"], False)
        assert int(block["timestamp"], 16) == case["time"], label
        assert receipt["status"] == hex(int(case["status"])), (label, receipt)
        assert all(x["address"] == address for x in receipt["logs"])
        assert [dict(topics=x["topics"], data=x["data"]) for x in receipt["logs"]] == case["logs"], label
        digest_tx = receipt["transactionHash"]
        frame = rpc.call("debug_traceTransaction", digest_tx, {"tracer": "callTracer"})
        assert not frame.get("calls") and frame.get("output", "0x") == case["output"], (label, frame)
        assert frame.get("error") == (None if case["status"] else "execution reverted"), (label, frame)
        check_slots(case["state"], label)
        gas[label] = int(receipt["gasUsed"], 16)
        trace = rpc.call("debug_traceTransaction", digest_tx, {
            "disableMemory": True, "disableStack": True, "disableStorage": True})
        assert trace["structLogs"] and trace["failed"] != case["status"]
        reads[label] = sum(x["op"] == "SLOAD" for x in trace["structLogs"])
        transient[label] = sum(x["gasCost"] for x in trace["structLogs"] if x["op"] in ("TLOAD", "TSTORE"))
        if policy == "local":
            assert transient[label] == 0
        elif case["status"]:
            # The reference compiler can eliminate redundant writes to the lock
            # because these methods have no external calls.
            if case["mode"] == "view":
                assert transient[label] == 100
            elif policy == "fixed":
                assert transient[label] == 300
            else:
                assert 100 <= transient[label] <= 300
    return dict(deploy=int(good["gasUsed"], 16), deploy_value=int(bad["gasUsed"], 16),
                gas=gas, transient=transient, sloads=reads)


def compare(rpc, candidate):
    source, native, abi, init, rt = candidate
    users = rpc.call("eth_accounts")[:2]
    ids = {sig: rpc.keccak(sig.encode())[2:10] for sig in SIGNATURES}
    initial, cases = history(rpc, ids, users[0], 101)
    boundary = history(rpc, ids, users[0], MAX, overflow=True)
    rows, hashes = [], {"fixed": source}
    for kind in ("fixed", "local", "guarded"):
        if kind == "fixed":
            images = {(init, rt): [kind]}
        else:
            hashes[kind], images = references(NAME, kind == "guarded", abi, ids, normalize=normalize)
        for (start, code), labels in images.items():
            try:
                with isolated(rpc):
                    result = replay(rpc, users, start, code, initial, cases, kind)
                with isolated(rpc):
                    control = replay(rpc, users, start, code, *boundary, kind)
            except Exception as error:
                raise RuntimeError((kind, labels)) from error
            rows.append(dict(kind=kind, labels=labels, init_bytes=len(start), runtime_bytes=len(code),
                             init_sha256=digest(start), runtime_sha256=digest(code),
                             **result, overflow_control=control))
    return {NAME: dict(source_sha256=hashes, native_decide_facts=native, selectors=ids, users=users,
                       initial=initial, cases=cases, overflow_control=dict(initial=boundary[0], cases=boundary[1]),
                       measurements=rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    parser.add_argument("--package", type=Path, help="verify an existing Schedule package before measuring")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    tools = toolchain.activate()
    with TemporaryDirectory() as tmp:
        path = args.package.resolve() if args.package else Path(tmp) / NAME
        candidate = package(NAME, path, args.package is not None, "fixed")
    with anvil("--steps-tracing") as node:
        rpc = chain.RPC(node.conn.port)
        with closing(rpc.conn):
            check_gas_schedule(rpc)
            contracts = compare(rpc, candidate)
    report = dict(tools=tools, hardfork="Cancun", contracts=contracts)
    table = summary(contracts, "fixed")
    print(table, end="")
    for file, text in [("measurements.json", json.dumps(report, indent=2)+"\n"), ("summary.tsv", table),
                       ("calls.tsv", calls(contracts, "fixed"))]:
        path = RESULTS / "schedule" / file
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif path.read_text() != text:
            raise SystemExit(f"measurement differs from {path}")


if __name__ == "__main__":
    main()
