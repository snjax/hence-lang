"""Deliver literal initcode, runtime and ABI for a pinned Lean DSL model.

Treat shipped source as bytes. Never add its directory to the import path.
The independent model and certificate modules come from the local checkout.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import verify
from verify_market import IMAGES, images, read

ROOT = verify.ROOT
LABEL = "ThreePool"
APPROVED = ROOT / "FormalEVM/DSL" / LABEL
SOURCES = ("Contract.lean", "Assets.lean", "Liquidity.lean", "State.lean", "Math.lean")
RECURRENCES = ("Invariant.fem", "Reserve.fem")
FORMULAS = ROOT / "examples/checked/solvers"
FILES = {*SOURCES, *RECURRENCES, *IMAGES, "abi.json"}
MODULE = "FormalEVM.ThreePool.External"


def literal(name, bs):
    # Short chains of appends keep the elaborator independent of image size.
    rows = [bs[i:i+512] for i in range(0, len(bs), 512)]
    parts = [f"{name}_{i}" for i in range(len(rows))]
    chunks = "".join(f"private def {key} : EVM.Bytes := {list(row)}\n"
                     for key, row in zip(parts, rows))
    return chunks + f"def {name} : EVM.Bytes := " + " ++ ".join(parts) + "\n"


def request(files):
    init, runtime = images(files)
    expected = f"""import {MODULE}
import FormalEVM.ThreePool.Solvers
import FormalEVM.DSL.Fixed.Json
namespace FormalEVM.Request
open ThreePool IR.Auto.Batch.Timed
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

{literal("boot", init)}
{literal("body", runtime)}
def invSource : List Nat := {list(files["Invariant.fem"])}
def reserveSource : List Nat := {list(files["Reserve.fem"])}
def Required : Prop :=
  Certified boot body creationPlan DSL.ThreePool.init storage Bounds
    plan DSL.ThreePool.Events.all DSL.ThreePool.methods groups Ready ∧
  Lifetime boot body creationPlan DSL.ThreePool.init storage Bounds plan DSL.ThreePool.methods groups Ready ∧
  TotalWithRegistry boot body creationPlan DSL.ThreePool.init storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses ∧
  TotalWithChecks (IR.Auto.FrameProof.Remote.InterfacesOn ThreePool.peerMethods)
    boot body creationPlan DSL.ThreePool.init storage Bounds
    plan DSL.ThreePool.methods groups Ready ThreePool.peerAddresses ∧
  DSL.ThreePool.abi.valid = true ∧
  ∃ (pc start out reject : Nat) (inv res : IR.Checked.Loop.Update),
    inv.source = invSource ∧ res.source = reserveSource ∧
    ThreePool.Math.Auto.Certified body pc start out reject inv res

#eval IO.println ("ABI " ++ DSL.ThreePool.abi.json.compress)
end FormalEVM.Request
"""
    binding = """import Expected
namespace FormalEVM.Request
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000
theorem delivered : Required := by
  have bootBytes : boot = ThreePool.init := by decide +kernel
  have bodyBytes : body = ThreePool.code := by decide +kernel
  unfold Required
  rw [bootBytes,bodyBytes]
  refine ⟨ThreePool.certified, ThreePool.lifetime, ThreePool.totalWithPeers,
    ThreePool.totalWithInterfaces, DSL.ThreePool.valid, _, _, _, _,
    ThreePool.invUpdate, ThreePool.outUpdate, ?_, ?_, ThreePool.compiled⟩ <;> decide +kernel
#print axioms delivered
end FormalEVM.Request
"""
    return expected, binding


def approved(source):
    files = read(source, SOURCES)
    if files != read(APPROVED, SOURCES):
        raise ValueError("Selected DSL differs from the local certified modules")
    return files | read(FORMULAS, RECURRENCES)


def load(source, folder):
    if folder.is_symlink() or {p.name for p in folder.iterdir()} != FILES:
        raise ValueError("Unexpected package contents")
    files = read(folder, FILES)
    if any(files[k] != data for k, data in approved(source).items()):
        raise ValueError("Packaged DSL differs from the selected source")
    return files


def certify(files):
    if {k: files[k] for k in SOURCES} != read(APPROVED, SOURCES):
        raise ValueError("Packaged DSL differs from the local certified modules")
    package = {"Certificate.lean": "import Expected\n"}
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        abi = verify.replay(package, Path(tmp), *request(files)).encode()
    if "abi.json" in files and files["abi.json"] != abi:
        raise ValueError("ABI differs from the canonical DSL interface")
    return abi


def build():
    verify.WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", MODULE, "FormalEVM.DSL.Fixed.Json"], cwd=ROOT, check=True)


def emit(source):
    # The candidate generator is never imported when checking a shipment.
    sys.path.insert(0, str(ROOT))
    try:
        from backend import three_pool
    finally:
        sys.path.pop(0)
    files = approved(source)
    body, _, _ = three_pool.runtime()
    for key, raw in zip(IMAGES, (three_pool.creation(body), body)):
        files[key] = b"0x" + raw.hex().encode() + b"\n"
    return files


def run(source, folder, *, export=False):
    build()
    files = emit(source) if export else load(source, folder)
    files["abi.json"] = certify(files)
    if export:
        folder.mkdir(parents=True)
        for name, data in files.items():
            (folder / name).write_bytes(data)
    for name, image in zip(IMAGES, images(files)):
        print(name, len(image), hashlib.sha256(image).hexdigest())
    checks = {k: hashlib.sha256(v).hexdigest() for k, v in files.items()}
    print(f"Replayed {LABEL}. SHA256 " + json.dumps(checks, sort_keys=True))
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="independent directory of approved Lean DSL files")
    parser.add_argument("package", type=Path)
    parser.add_argument("--export", action="store_true", help="create a fresh checked package")
    args = parser.parse_args()
    try:
        run(args.source, args.package, export=args.export)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Verification failed: {exc}\n")


if __name__ == "__main__":
    main()
