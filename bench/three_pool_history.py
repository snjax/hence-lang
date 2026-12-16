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


def replay(folder, report_path):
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
            steps = limits.run(node, report, folder, True)
        rows, gas = record(node.rpc, ROLES, codes, methods)
        assert len(rows) == len(steps) + 9 and len(steps) == 55
    result = serialize(rows, gas, "ThreePool")
    receipt = validate(result)
    for part, code in zip(PARTS, images[0], strict=True):
        result[f"pool.{part}.hex"] = "0x" + code.hex() + "\n"
    result["report.json"] = json.dumps(report, indent=2, sort_keys=True) + "\n"
    info = dict(anvil=toolchain.TOOLS["anvil"][0], hardfork="Cancun", images=manifest,
                deployOrder=ROLES, indices=roles, history=receipt,
                reportSha256=sha256(result["report.json"].encode()).hexdigest())
    result["inputs.json"] = json.dumps(info, indent=2, sort_keys=True) + "\n"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, help="ThreePool directory with creation.hex and runtime.hex")
    parser.add_argument("--report", type=Path, help="ThreePool gas report.json")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate artifacts from local builds")
    mode.add_argument("--check", action="store_true", help="compare all artifacts, using frozen inputs by default")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    if args.check and args.package is None and args.report is None:
        with TemporaryDirectory() as directory:
            folder = Path(directory)
            for part in PARTS:
                (folder / f"{part}.hex").write_bytes((OUT / f"pool.{part}.hex").read_bytes())
            result = replay(folder, OUT / "report.json")
    else:
        result = replay(args.package or ROOT / ".work/ThreePool",
                        args.report or ROOT / ".work/ThreePoolGas/report.json")
    for name, text in result.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_bytes(text.encode())
        if args.check:
            assert (OUT / name).read_bytes() == text.encode(), f"{name} differs"
    print(result["gas.tsv"], end="")


if __name__ == "__main__":
    main()
