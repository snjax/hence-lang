"""Differential Cancun calls and precise gas admission tests for stateful formulas."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from compare import compare
from run import MAX, chain, check_gas_schedule, execute, hexfile, intrinsic, isolated, toolchain, word

ROOT = toolchain.ROOT
READ, UPDATE = "read()", "update(uint256)"
FORMULAS = {"Sample": lambda x, y: (x+y)//2, "CheckedSum": lambda x, y: x+y}


def raw(x):
    return "0x" + word(x).hex()


def state(rpc, address):
    return int(rpc.call("eth_getStorageAt", address, raw(0), "latest"), 16)


def gas_limits(rpc, base, read, update, calc, meter):
    """Pair a transaction just short with one exactly on the admission boundary."""
    rows = {}
    read_cost, to_store = {"standard": (83, 86), "plain": (61, 82), "checked": (61, 95)}[meter["layout"]]
    address = base["to"]
    for warm in (False, True):
        access = [{"address": address, "storageKeys": [raw(0)]}] if warm else []
        load = 100 if warm else 2100
        for label, x, y in (("read", 11, None), ("noop", 0, 0), ("create", 0, 2),
                            ("replace", 5, 7), ("reduce", 1, 0), ("maximum", MAX, 0)):
            data = read if y is None else update + word(y)
            n = x if y is None else calc(x, y)
            if y is None:
                need = spent = read_cost + load
            else:
                fee = 100 if x == n else (20_000 if not x else 2900)
                pre = to_store + load + meter["inlineGas"]
                need = pre + max(2301, fee + 13)
                spent = pre + fee + 13
            tx = dict(base, data="0x" + data.hex(), accessList=access)
            entry = intrinsic(data) + (4300 if warm else 0)
            # Actual receipts include the storage refund, limited to 1/5 of gross gas.
            refund = min(4800, (entry+spent)//5) if x and n == 0 else 0
            tx["gas"] = hex(entry + need - 1)
            rpc.call("anvil_setStorageAt", address, raw(0), raw(x))
            assert state(rpc, address) == x
            short = rpc.send(tx)
            assert short["status"] == "0x0" and int(short["gasUsed"], 16) == entry+need-1, short
            assert not short["logs"] and state(rpc, address) == x
            trace = rpc.call("debug_traceTransaction", short["transactionHash"], {"tracer": "callTracer"})
            reason = "out of gas" if spent == need else "out of gas: not enough gas for reentrancy sentry"
            assert trace["error"] == reason and not trace.get("calls"), trace
            tx["gas"] = hex(entry + need)
            enough = execute(rpc, tx, (True, raw(n)))
            assert state(rpc, address) == n
            assert int(enough["gasUsed"], 16) == entry+spent-refund, enough
            rows[("warm." if warm else "cold.") + label] = {
                "x": x, "y": y, "return": n, "minimum": need, "charge": spent, "refund": refund,
                "oneLess": reason}
    return rows


def measure(rpc, init, code, read, update, calc, meter=None):
    base = {"from": rpc.call("eth_accounts")[0], "gas": hex(1_000_000)}
    launch = dict(base, data="0x" + init.hex())
    calls = {"read": {}, "write": {}, "revert": {}}
    with isolated(rpc):
        unpayable = execute(rpc, dict(launch, value="0x1"), (False, "0x"))
        receipt = execute(rpc, launch, (True, "0x" + code.hex()))
        address = receipt["contractAddress"]
        price = int(receipt["gasUsed"], 16)
        assert rpc.call("eth_getCode", address, "latest") == "0x" + code.hex()
        base["to"] = address

        def call(label, x, data, value=0):
            assert state(rpc, address) == x
            value_in = int.from_bytes(data[4:36], "big")
            if not value and data.startswith(read):
                kind, n = "read", x
            elif not value and data.startswith(update) and len(data) >= 36 and calc(x, value_in) <= MAX:
                kind, n = "write", calc(x, value_in)
            else:
                kind, n = "revert", x
            tx = dict(base, data="0x" + data.hex(), value=hex(value))
            result = execute(rpc, tx, (False, "0x") if kind == "revert" else (True, raw(n)))
            assert state(rpc, address) == n
            calls[kind][label] = int(result["gasUsed"], 16)
            return n

        # First a real transaction history, then explicit storage boundary fixtures.
        x = call("initial", 0, read)
        for i, y in enumerate((0, 2, 7, MAX, MAX, 0, 99)):
            x = call("sequence" + str(i), x, update + word(y))
        call("final", x, read)
        call("readTail", x, read + b"\xff")
        call("valueRead", x, read, 1)
        call("valueUpdate", x, update + word(1), 1)
        call("unknown", x, bytes(36))
        for n in range(36):
            call(f"short{n}", x, (update + word(1))[:n])
        for label, x, y in (("maxZero", MAX, 0), ("zeroMax", 0, MAX), ("maxMax", MAX, MAX),
                            ("odd", MAX - 2, MAX - 4), ("oneMax", 1, MAX), ("oneZero", 1, 0),
                            ("half", 1 << 255, 1 << 255), ("exact", MAX - 1, 1), ("tail", 2, 3)):
            rpc.call("anvil_setStorageAt", address, raw(0), raw(x))
            call(label, x, update + word(y) + (b"\xfe\xff" if label == "tail" else b""))
        limits = {}
        if meter is not None:
            assert meter["deployment"] == price
            limits = gas_limits(rpc, base, read, update, calc, meter)
        return {"creation_bytes": len(init), "runtime_bytes": len(code),
                "creation_sha256": hashlib.sha256(init).hexdigest(),
                "runtime_sha256": hashlib.sha256(code).hexdigest(),
                "deploy": price, "deploy_with_value": int(unpayable["gasUsed"], 16),
                "calls": calls, "totals": {k: sum(d.values()) for k, d in calls.items()},
                "admission": limits}


def benchmark(name, package):
    versions = toolchain.activate()
    init, code = (hexfile(package / file) for file in ("creation.hex", "runtime.hex"))
    meter = json.loads((package / "meter.json").read_text())
    results = []
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        ids = {method: rpc.keccak(method.encode())[2:10] for method in (READ, UPDATE)}
        assert ids == {READ: f"{meter['readSelector']:08x}", UPDATE: f"{meter['updateSelector']:08x}"}
        variants = {(init, code): ["candidate"]}
        for setting, (deploy, runtime, selectors) in toolchain.builds(name):
            assert selectors == ids
            variants.setdefault((bytes.fromhex(deploy), bytes.fromhex(runtime)), []).append(setting)
        read, update = (bytes.fromhex(ids[key]) for key in (READ, UPDATE))
        print(f"{name:26} {'init':>5} {'code':>5} {'deploy':>7} {'read':>7} {'write':>8} {'revert':>8}")
        for (deploy, runtime), settings in variants.items():
            try:
                row = measure(rpc, deploy, runtime, read, update, FORMULAS[name],
                              meter if "candidate" in settings else None)
            except Exception as e:
                raise RuntimeError(f"Measurement failed for {settings}") from e
            totals = row["totals"]
            print(f"{settings[0]:26} {len(deploy):5} {len(runtime):5} {row['deploy']:7} "
                  f"{totals['read']:7} {totals['write']:8} {totals['revert']:8}", flush=True)
            results.append({"settings": settings, **row})
    compare(results)
    return {"tools": versions, "fork": "cancun", "results": results}


def digests(name, package):
    paths = [ROOT / "examples/cells" / (name + ".hence"),
             *(ROOT / "bench" / f"{name}.{suffix}" for suffix in ("sol", "lithe")),
             *(package / file for file in ("abi.json", "Certificate.lean", "inline.hex", "meter.json"))]
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="reproduce existing verified packages")
    cli.add_argument("--output", type=Path, default=ROOT / ".work/cell.json")
    args = cli.parse_args()
    reports = {}
    for name in FORMULAS:
        source = ROOT / "examples/cells" / f"{name}.hence"
        cmd = [sys.executable, ROOT / "scripts/cell.py", source] + (["--check"] if args.check else [])
        subprocess.run(cmd, cwd=ROOT, check=True)
        reports[name] = benchmark(name, ROOT / ".work" / name)
        reports[name]["sha256"] = digests(name, ROOT / ".work" / name)
    args.output.write_text(json.dumps(reports, indent=2) + "\n")


if __name__ == "__main__":
    main()
