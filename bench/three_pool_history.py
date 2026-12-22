"""Record and check the exact-limit ThreePool workload from a fresh Cancun chain."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from anvil_history import record, serialize

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import fixed_project_history
import fixed_project_replay
from gas_meter import access_fee, access_list
import test_three_pool_limits as limits
from test_three_pool_limits import curve, toolchain

OUT = ROOT / "bench/results/three_pool"
ROLES = ("coin0", "coin1", "coin2", "lp", "pool")
INDICES = (1, 1, 1, 2, 0)
SOURCES = ("bench/results/three_pool/pool", "backend/token", "backend/curve_lp")
PARTS = ("creation", "runtime")


def artifacts(folder):
    images, manifest = [], []
    for i, source in enumerate(SOURCES):
        entry, codes = {}, []
        for part in PARTS:
            path = f"{source}.{part}.hex"
            code = limits.hexcode(folder / f"{part}.hex" if i == 0 else ROOT / path)
            entry[part] = dict(path=path, bytes=len(code), sha256=sha256(code).hexdigest())
            codes.append(code)
        manifest.append(entry)
        images.append(codes)
    return images, manifest


def validate(result):
    """Read the actual serialized data through the project's receipt parser."""
    with TemporaryDirectory() as directory:
        path = Path(directory)
        for name, content in result.items():
            (path / name).write_bytes(content.encode())
        workload = fixed_project_history.read(path / "history.jsonl", ROLES[-1], ROLES[:-1], INDICES[:-1])
        return fixed_project_replay.Replay(workload, path / "gas.tsv", "ThreePool").report()


def access_plan(node, rows):
    """Use addresses from the ordinary deployment and the actual token storage layout."""
    addr = {row["role"]: row["to"] for row in rows if row["type"] == "CREATE"}

    def item(role, *keys):
        return dict(address=addr[role], storageKeys=[f"0x{k:064x}" for k in keys])

    def slot(owner, root):
        return int(node.rpc("web3_sha3", "0x" + curve.words(owner, root)), 16)

    wallet, reserve = slot(node.sender, 0), slot(addr["pool"], 0)
    allowance = slot(addr["pool"], slot(node.sender, 1))
    return {
        1: [item("coin0", wallet)],
        2: [item("coin1", wallet, wallet), item("coin1", wallet)],
        4: [item("lp", 0)],
        5: [item("pool", 0, 1, 2, 8, 9)],
        6: [item("lp", 0)],
        7: [item("coin0", allowance)],
        10: [item("lp", 0, 1), item("coin0", allowance, wallet, reserve), item("coin1"), item("coin2")],
        11: [item("pool", 3, 4, 5, 6)],
        13: [item("coin0"), item("coin1")],
        15: [item("coin2", reserve, wallet, allowance), item("coin0", reserve, wallet)],
        17: [item("coin1", allowance, wallet, reserve)],  # child succeeds before pool reverts
        20: [item("lp", 1)],
        63: [item("pool", 8, 8), item("pool", 8)],
    }


def collect(node, report, folder, codes, methods, plan):
    rpc = node.rpc
    index = 0

    def send(method, *params, **kwargs):
        nonlocal index
        if method == "eth_sendTransaction":
            index += 1
            if entries := plan.get(index):
                tx, = params
                # Pay intrinsic charges separately, retaining the original frame budget.
                gas = int(tx["gas"], 16) + access_fee(access_list(entries))
                params = (dict(tx, gas=hex(gas), accessList=entries),)
        return rpc(method, *params, **kwargs)

    with patch.object(node, "rpc", send):
        steps = limits.run(node, report, folder, True)
    rows, gas = record(rpc, ROLES, codes, methods, access_lists=plan, check_failures=True)
    assert len(rows) == index == len(steps) + 9 and len(steps) == 55
    # limits.run records all five roots and checks frame budgets for pool calls.
    # Check the same budget and each touched root for deployments and direct calls.
    setup = []
    for row in rows[:9]:
        assert not row["children"]
        block = hex(row["index"])
        tx, = rpc("eth_getBlockByNumber", block, False)["transactions"]
        trace = rpc("debug_traceTransaction", tx, {"tracer": "callTracer"})
        root = rpc("eth_getProof", row["to"], [], block)["storageHash"]
        setup.append((trace["gas"], root))
    return rows, gas, (setup, steps)


def compare(before, after, plan):
    baseline, ordinary, effects = before
    rows, gas, actual = after
    assert actual == effects, "frame budgets, traces, logs or storage roots differ"
    for name, text in serialize(baseline, ordinary, "ThreePool").items():
        assert (OUT / name).read_bytes() == text.encode(), f"baseline {name} differs"
    changes = []
    for a, b, old, new in zip(baseline, rows, ordinary, gas, strict=True):
        index = a["index"]
        if entries := plan.get(index):
            fee = access_fee(access_list(entries))
            assert b == dict(a, accessList=entries, gasLimit=a["gasLimit"] + fee), index
            changes.append(dict(index=index, intrinsicExtra=fee, baseline=old, gasUsed=new, delta=new-old))
        else:
            assert a == b and old == new, index
    assert len(changes) == len(plan)
    return dict(baseline=sum(ordinary), delta=sum(gas)-sum(ordinary), changes=changes)


def replay(folder, report_path, access=False):
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    report = json.loads(report_path.read_bytes())
    images, manifest = artifacts(folder)
    roles = dict(zip(ROLES, INDICES, strict=True))
    codes = {role: images[i] for role, i in roles.items()}
    with patch.dict(os.environ, PATH=str(toolchain.BIN) + os.pathsep + os.environ["PATH"]), curve.anvil() as node:
        assert node.rpc("eth_blockNumber") == "0x0"

        def keccak(payload):
            return bytes.fromhex(node.rpc("web3_sha3", "0x" + payload.hex())[2:])

        with patch.object(curve, "keccak256", keccak):
            methods = {m["selector"]: m["signature"].split("(")[0] for m in report["methods"]}
            for sig in ("approve(address,uint256)", "set_minter(address)"):
                methods[curve.data(sig)] = sig.split("(")[0]
            if access:
                snap = node.rpc("evm_snapshot")
            sample = collect(node, report, folder, codes, methods, {})
            if access:
                baseline = sample
                assert node.rpc("evm_revert", snap)
                node.timestamp = curve.T0
                plan = access_plan(node, baseline[0])
                sample = collect(node, report, folder, codes, methods, plan)
                comparison = compare(baseline, sample, plan)
            rows, gas, _ = sample
    result = serialize(rows, gas, "ThreePool")
    receipt = validate(result)
    inputs = {"report.json": json.dumps(report, indent=2, sort_keys=True) + "\n"}
    for part, code in zip(PARTS, images[0], strict=True):
        inputs[f"pool.{part}.hex"] = "0x" + code.hex() + "\n"
    info = dict(anvil=toolchain.TOOLS["anvil"][0], hardfork="Cancun", images=manifest,
                deployOrder=ROLES, indices=roles, history=receipt,
                reportSha256=sha256(inputs["report.json"].encode()).hexdigest())
    if access:
        for name, text in inputs.items():
            assert (OUT / name).read_bytes() == text.encode(), f"baseline {name} differs"
        info["accessList"] = comparison
    else:
        result.update(inputs)
    result["inputs.json"] = json.dumps(info, indent=2, sort_keys=True) + "\n"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, help="ThreePool directory with creation.hex and runtime.hex")
    parser.add_argument("--report", type=Path, help="ThreePool gas report.json")
    parser.add_argument("--access-list", action="store_true",
                        help="compare ordinary and prewarmed executions, storing receipts under access/")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate artifacts (using frozen inputs for --access-list)")
    mode.add_argument("--check", action="store_true", help="compare all artifacts, using frozen inputs by default")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    out = OUT / "access" if args.access_list else OUT
    if (args.check or args.access_list) and args.package is None and args.report is None:
        with TemporaryDirectory() as directory:
            folder = Path(directory)
            for part in PARTS:
                (folder / f"{part}.hex").write_bytes((OUT / f"pool.{part}.hex").read_bytes())
            result = replay(folder, OUT / "report.json", args.access_list)
    else:
        result = replay(args.package or ROOT / ".work/ThreePool",
                        args.report or ROOT / ".work/ThreePoolGas/report.json", args.access_list)
    for name, text in result.items():
        if args.write:
            out.mkdir(parents=True, exist_ok=True)
            (out / name).write_bytes(text.encode())
        if args.check:
            assert (out / name).read_bytes() == text.encode(), f"{name} differs"
    print(result["gas.tsv"], end="")


if __name__ == "__main__":
    main()
