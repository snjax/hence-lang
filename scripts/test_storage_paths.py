"""Infer storage paths from relocated code. --recheck replays the LP proofs."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import storage_paths
from pool_workspace import ROOT, stage

sys.path.insert(0, str(ROOT / "backend"))
import curve_lp
from generate import Image


def controls():
    # PUSH literals may contain jumps and storage opcodes. Trace both branches
    # with one storage read and merge at a shared return block.
    for offset in (0, 1, 254, 65535):
        img = Image()
        img.emit("STOP " * offset)
        img.emit("entry: 0x575455 POP 0 LOAD @right JUMPI 0 SLOAD @join JUMP")
        img.emit("right: DEST 1 SLOAD @join JUMP join: DEST 0 STORE 32 0 RETURN")
        code = img.link()
        rows = storage_paths.discover(code, [offset], [])
        assert len(rows) == 6
        assert rows[-1][1:] == (img.labels["join"], len(code)-1, "v", [])
    for hexdata in ("54", "5f55", "55", "5f56", "60", "33f1", "5f5f5256",
                    "600256", "605b600156", "5f60405200", "5f"):
        try:
            storage_paths.discover(bytes.fromhex(hexdata), [0], [])
        except ValueError:
            continue
        raise AssertionError("unexpected lift of " + hexdata)


def relocated(recheck):
    stock = dict(curve_lp.artifacts())
    routes = curve_lp.DEFAULT_ROUTES[::-1]
    moved = dict(curve_lp.artifacts((curve_lp.readers, curve_lp.rename, curve_lp.issue), routes))
    # Include the second-stage dispatch jump (name collides with minter).
    import json
    before, after = [json.loads(build["backend/curve_lp.json"]) for build in (stock, moved)]
    assert all(before[name] != after[name] for name, _ in routes)
    assert stock.keys() == moved.keys()
    for block in ("IssueBlocks", "ReadBlocks", "Arguments", "RenameBlocks"):
        path = f"FormalEVM/CurveLP/{block}.lean"
        assert stock[path] != moved[path], block
    assert stock["backend/curve_lp.runtime.hex"] != moved["backend/curve_lp.runtime.hex"]
    if recheck:
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage(root)
            for file, source in moved.items():
                (root / file).write_text(source)
            subprocess.run(["lake", "build", "FormalEVM.CurveLP.Catalog", "FormalEVM.ThreePool.Rename"],
                           cwd=root, check=True)
            for test in ("Dispatch", "Issue", "Catalog", "Text"):
                subprocess.run(["lake", "env", "lean", "--trust=0", f"FormalEVM/CurveLP/{test}.lean"],
                               cwd=root, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    controls()
    relocated(args.recheck)
    print("Recovered relocated LP blocks" + (" and rechecked linked Lean modules" if args.recheck else ""))
