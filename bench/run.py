"""Regression measurements for checked uint256 arithmetic, using real transactions."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import operator
from pathlib import Path
import sys

import toolchain

# Reuse the repository's private, ephemeral JSON-RPC node and receipt polling.
sys.path.insert(0, str(toolchain.ROOT / "experiment/erc20"))
import chain

MAX = (1 << 256) - 1
# Each row carries seven successes and four arithmetic rejections. The first
# success also supplies valid arguments for isolated ABI and value checks.
OPERATIONS = {
    "add": (operator.add, "sum", "overflow",
            [(1, 2), (0, 0), (MAX, 0), (0, MAX), (MAX - 1, 1),
             (1 << 128, (1 << 128) - 1), (MAX // 3, 2 * MAX // 3)],
            [(MAX, 1), (1, MAX), (MAX, MAX), (1 << 255, 1 << 255)]),
    "sub": (operator.sub, "difference", "underflow",
            [(2, 1), (0, 0), (MAX, 0), (MAX, MAX), (MAX, 1),
             (1 << 128, (1 << 128) - 1), (1 << 255, 1)],
            [(0, 1), (0, MAX), (MAX - 1, MAX), ((1 << 255) - 1, 1 << 255)]),
    "mul": (operator.mul, "product", "overflow",
            [(2, 3), (0, 0), (0, MAX), (MAX, 0), (MAX, 1), (1, MAX), (MAX // 3, 3)],
            [(MAX, 2), (2, MAX), (MAX, MAX), (1 << 128, 1 << 128)]),
    "div": (operator.floordiv, "quotient", "division_by_zero",
            [(7, 3), (0, 1), (0, MAX), (MAX, MAX), (MAX, 1), (1, MAX), (MAX, 1 << 255)],
            [(0, 0), (1, 0), (MAX, 0), (1 << 128, 0)]),
}


def hexfile(path):
    data = bytes.fromhex(path.read_text().strip().removeprefix("0x"))
    if not data:
        raise ValueError(f"empty bytecode in {path}")
    return data


def word(n):
    return n.to_bytes(32, "big")


def cases(selector, spec):
    def encode(x, y):
        return selector + word(x) + word(y)

    _, success, failure, valid, invalid = spec
    canonical = encode(*valid[0])
    for x, y in valid:
        yield success, encode(x, y), 0
    for tail in [b"\0", b"\xff", selector, bytes(range(256))]:
        yield "trailing", canonical + tail, 0
    for x, y in invalid:
        yield failure, encode(x, y), 0
    for v in [1, 1 << 64]:
        yield "value", canonical, v
    for n in range(68):
        yield "truncated", canonical[:n], 0
    for mask in [1 << i for i in range(32)]:
        bad = int.from_bytes(selector, "big") ^ mask
        yield "unknown", bad.to_bytes(4, "big") + canonical[4:], 0
    for b in [0, 255]:
        yield "unknown", bytes([b]) * 68, 0


def oracle(selector, data, value, spec):
    if value or len(data) < 68 or data[:4] != selector:
        return False, "0x"
    x, y = int.from_bytes(data[4:36], "big"), int.from_bytes(data[36:68], "big")
    try:
        z = spec[0](x, y)
    except ZeroDivisionError:
        return False, "0x"
    return (True, "0x" + word(z).hex()) if 0 <= z <= MAX else (False, "0x")


def intrinsic(data):
    return 21_000 + sum(16 if byte else 4 for byte in data)


@contextmanager
def isolated(rpc):
    snapshot = rpc.call("evm_snapshot")
    try:
        yield
    finally:
        if not rpc.call("evm_revert", snapshot):
            raise RuntimeError("Anvil snapshot restore failed")


def check_gas_schedule(rpc):
    # The hardFork name alone doesn't guarantee Cancun gas accounting.
    with isolated(rpc):
        assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
        sender, receiver = rpc.call("eth_accounts")[:2]
        data = bytes(range(256))
        tx = {"from": sender, "to": receiver, "data": "0x" + data.hex(), "gas": hex(100_000)}
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1" and int(receipt["gasUsed"], 16) == intrinsic(data), receipt


def execute(rpc, tx, expected, *, logs=()):
    observed = rpc.query(tx)
    assert expected == observed, (tx, expected, observed)
    receipt = rpc.send(tx)
    assert receipt["status"] == hex(int(expected[0])), receipt
    assert chain.logs(receipt) == list(logs), (tx, logs, receipt)
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    assert trace.get("output", "0x") == expected[1], trace
    assert trace.get("error") == (None if expected[0] else "execution reverted"), trace
    assert not trace.get("calls"), trace
    return receipt


def measure(rpc, creation, runtime, selector, spec):
    sender = rpc.call("eth_accounts")[0]
    base = {"from": sender, "gas": hex(1_000_000)}
    init = dict(base, data="0x" + creation.hex())
    with isolated(rpc):
        failed = execute(rpc, dict(init, value="0x1"), (False, "0x"))
        deploy = execute(rpc, init, (True, "0x" + runtime.hex()))
        address = deploy["contractAddress"]
        assert rpc.call("eth_getCode", address, "latest") == "0x" + runtime.hex()
        calls = {}
        for label, data, value in cases(selector, spec):
            tx = dict(base, to=address, data="0x" + data.hex(), value=hex(value))
            expected = oracle(selector, data, value, spec)
            assert expected[0] == (label in {spec[1], "trailing"}), label
            receipt = execute(rpc, tx, expected)
            used = int(receipt["gasUsed"], 16)
            group = calls.setdefault(label, {"gas": [], "execution": []})
            group["gas"].append(used)
            group["execution"].append(used - intrinsic(data))
        return {
            "creation_bytes": len(creation), "runtime_bytes": len(runtime),
            "creation_sha256": hashlib.sha256(creation).hexdigest(),
            "runtime_sha256": hashlib.sha256(runtime).hexdigest(),
            "deploy": int(deploy["gasUsed"], 16), "deploy_with_value": int(failed["gasUsed"], 16),
            "calls": calls,
        }


def run(creation, runtime, op="add", *, contract=None, spec=None):
    spec = OPERATIONS[op] if spec is None else spec
    signature = op + "(uint256,uint256)"
    _, success, _, valid, _ = spec
    versions = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        selector = bytes.fromhex(rpc.keccak(signature.encode())[2:10])
        variants = {(creation, runtime): ["candidate"]}
        for compiler, (init, deployed, selectors) in toolchain.builds(contract or op.capitalize()):
            assert selectors == {signature: selector.hex()}, (compiler, selectors)
            key = (bytes.fromhex(init), bytes.fromhex(deployed))
            variants.setdefault(key, []).append(compiler)
        print(f"{op}{valid[0]}")
        print(f"{'first equivalent config':26} {'init':>5} {'code':>5} {'deploy':>7} "
              f"{'call':>6} {'exec':>5} {'value exec':>11} {'unknown exec':>13}")
        results = []
        for (init, deployed), labels in variants.items():
            try:
                row = measure(rpc, init, deployed, selector, spec)
            except Exception as error:
                raise RuntimeError(f"Measurement failed for {labels}") from error
            results.append({"settings": labels, **row})
            calls = row["calls"]
            print(f"{labels[0]:26} {len(init):5} {len(deployed):5} {row['deploy']:7} "
                  f"{calls[success]['gas'][0]:6} {calls[success]['execution'][0]:5} "
                  f"{calls['value']['execution'][0]:11} {calls['unknown']['execution'][0]:13}")
    return {"signature": signature, "selector": selector.hex(), "tools": versions, "fork": "cancun",
            "results": results}


def check_wins(results, op):
    best = results[0]
    if len(best["settings"]) != 1:
        raise ValueError(f"candidate tied with {best['settings'][1:]}")
    for other in results[1:]:
        if best["deploy"] >= other["deploy"]:
            raise ValueError(f"deploy not cheaper than {other['settings']}")
        for label in (OPERATIONS[op][1], "trailing"):
            for a, b in zip(best["calls"][label]["gas"], other["calls"][label]["gas"], strict=True):
                if a >= b:
                    raise ValueError(f"{label} not cheaper than {other['settings']}: {a} >= {b}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--operation", choices=[*OPERATIONS, "all"], default="add")
    parser.add_argument("--creation", type=Path)
    parser.add_argument("--runtime", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path, help="require identical reference JSON")
    parser.add_argument("--require-win", action="store_true",
                        help="require lower deployment and every successful call gas than each baseline")
    args = parser.parse_args()
    if bool(args.creation) != bool(args.runtime) or (args.operation == "all" and args.creation):
        parser.error("supply both bytecode paths for a single operation or neither")
    operations = list(OPERATIONS) if args.operation == "all" else [args.operation]
    reports = {}
    for op in operations:
        creation = hexfile(args.creation or Path(f".work/{op}.creation.hex"))
        runtime = hexfile(args.runtime or Path(f".work/{op}.runtime.hex"))
        reports[op] = run(creation, runtime, op)
    report = reports if args.operation == "all" else reports[args.operation]
    if args.check and report != json.loads(args.check.read_text()):
        raise ValueError(f"measurement changed from {args.check}")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    if args.require_win:
        for op, data in reports.items():
            check_wins(data["results"], op)


if __name__ == "__main__":
    main()
