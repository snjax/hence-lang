"""Regression measurements for add(uint256,uint256), using real transactions."""
import argparse
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import sys

import toolchain

# Reuse the repository's private, ephemeral JSON-RPC node and receipt polling.
sys.path.insert(0, str(toolchain.ROOT / "experiment/erc20"))
import chain

SIG = "add(uint256,uint256)"
MAX = (1 << 256) - 1


def hexfile(path):
    data = bytes.fromhex(path.read_text().strip().removeprefix("0x"))
    if not data:
        raise ValueError(f"empty bytecode in {path}")
    return data


def word(n):
    return n.to_bytes(32, "big")


def cases(selector):
    def encode(x, y):
        return selector + word(x) + word(y)

    for x, y in [(1, 2), (0, 0), (MAX, 0), (0, MAX), (MAX - 1, 1),
                 (1 << 128, (1 << 128) - 1), (MAX // 3, 2 * MAX // 3)]:
        yield "sum", encode(x, y), 0
    for tail in [b"\0", b"\xff", selector, bytes(range(256))]:
        yield "trailing", encode(1, 2) + tail, 0
    for x, y in [(MAX, 1), (1, MAX), (MAX, MAX), (1 << 255, 1 << 255)]:
        yield "overflow", encode(x, y), 0
    for v in [1, 1 << 64]:
        yield "value", encode(1, 2), v
    for n in range(68):
        yield "truncated", encode(1, 2)[:n], 0
    for mask in [1 << i for i in range(32)]:
        bad = int.from_bytes(selector, "big") ^ mask
        yield "unknown", bad.to_bytes(4, "big") + word(1) + word(2), 0
    for b in [0, 255]:
        yield "unknown", bytes([b]) * 68, 0


def oracle(selector, data, value):
    if value or len(data) < 68 or data[:4] != selector:
        return False, "0x"
    z = int.from_bytes(data[4:36], "big") + int.from_bytes(data[36:68], "big")
    return (True, "0x" + word(z).hex()) if z <= MAX else (False, "0x")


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


def execute(rpc, tx, expected):
    observed = rpc.query(tx)
    assert expected == observed, (tx, expected, observed)
    receipt = rpc.send(tx)
    assert receipt["status"] == hex(int(expected[0])) and not receipt["logs"], receipt
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    assert trace.get("output", "0x") == expected[1], trace
    assert trace.get("error") == (None if expected[0] else "execution reverted"), trace
    assert not trace.get("calls"), trace
    return receipt


def measure(rpc, creation, runtime, selector):
    sender = rpc.call("eth_accounts")[0]
    base = {"from": sender, "gas": hex(1_000_000)}
    init = dict(base, data="0x" + creation.hex())
    with isolated(rpc):
        failed = execute(rpc, dict(init, value="0x1"), (False, "0x"))
        deploy = execute(rpc, init, (True, "0x" + runtime.hex()))
        address = deploy["contractAddress"]
        assert rpc.call("eth_getCode", address, "latest") == "0x" + runtime.hex()
        calls = {}
        for label, data, value in cases(selector):
            tx = dict(base, to=address, data="0x" + data.hex(), value=hex(value))
            expected = oracle(selector, data, value)
            assert expected[0] == (label in {"sum", "trailing"}), label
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


def run(creation, runtime):
    versions = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        selector = bytes.fromhex(rpc.keccak(SIG.encode())[2:10])
        variants = {(creation, runtime): ["candidate"]}
        for compiler, (init, deployed, selectors) in toolchain.builds("Add"):
            assert selectors == {SIG: selector.hex()}, (compiler, selectors)
            key = (bytes.fromhex(init), bytes.fromhex(deployed))
            variants.setdefault(key, []).append(compiler)
        print(f"{'first equivalent config':26} {'init':>5} {'code':>5} {'deploy':>7} "
              f"{'1+2':>6} {'exec':>5} {'value exec':>11} {'unknown exec':>13}")
        results = []
        for (init, deployed), labels in variants.items():
            try:
                row = measure(rpc, init, deployed, selector)
            except Exception as error:
                raise RuntimeError(f"Measurement failed for {labels}") from error
            results.append({"settings": labels, **row})
            calls = row["calls"]
            print(f"{labels[0]:26} {len(init):5} {len(deployed):5} {row['deploy']:7} "
                  f"{calls['sum']['gas'][0]:6} {calls['sum']['execution'][0]:5} "
                  f"{calls['value']['execution'][0]:11} {calls['unknown']['execution'][0]:13}")
    return {"signature": SIG, "selector": selector.hex(), "tools": versions, "fork": "cancun",
            "results": results}


def check_wins(results):
    best = results[0]
    if len(best["settings"]) != 1:
        raise ValueError(f"candidate tied with {best['settings'][1:]}")
    for other in results[1:]:
        if best["deploy"] >= other["deploy"]:
            raise ValueError(f"deploy not cheaper than {other['settings']}")
        for label in ("sum", "trailing"):
            for a, b in zip(best["calls"][label]["gas"], other["calls"][label]["gas"], strict=True):
                if a >= b:
                    raise ValueError(f"{label} not cheaper than {other['settings']}: {a} >= {b}")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--creation", type=Path, default=Path(".work/add.creation.hex"))
    parser.add_argument("--runtime", type=Path, default=Path(".work/add.runtime.hex"))
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path, help="require identical reference JSON")
    parser.add_argument("--require-win", action="store_true",
                        help="require lower deployment and every successful call gas than each baseline")
    args = parser.parse_args()
    report = run(hexfile(args.creation), hexfile(args.runtime))
    if args.check and report != json.loads(args.check.read_text()):
        raise ValueError(f"measurement changed from {args.check}")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    if args.require_win:
        check_wins(report["results"])


if __name__ == "__main__":
    main()
