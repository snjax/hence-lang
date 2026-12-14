"""Verify a pure-method package against a separate Lean DSL source without running a compiler."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def obligation(source, init, runtime, fragment):
    match = re.search(r"^\s*contract\s+([A-Za-z][A-Za-z0-9_]*)\s*\{", source, re.M)
    if not match:
        raise ValueError("Expected a contract in the independent source file")
    name = match[1]
    return f"""import Certificate
import FormalEVM.DSL.Syntax
import FormalEVM.DSL.Json
import FormalEVM.Proof.Deployment

namespace FormalEVM.Request
open scoped FormalEVM.DSL.Syntax

{source.strip()}

set_option maxRecDepth 8000

-- Independently elaborate the requested contract, then bind both images
-- read from disk. No result of the emitter occurs in the target type.
theorem delivered :
    ∃ name sig boot good bad method base price gas peak,
      Proof.Binary {name} name sig {list(init)} {list(runtime)} boot good bad method ∧
      Proof.Deployment.Price {name} {list(init)} {list(runtime)} base price ∧
      Proof.Inline method {list(fragment)} gas peak :=
  ⟨_,_,_,_,_,_,_,_,_,_, Certificates.{name}.certified, Certificates.{name}.deployment,
    Certificates.{name}.inlined⟩

#print axioms FormalEVM.Request.delivered
#eval IO.println ("ABI " ++ (DSL.abiJson {name}.abi).compress)

end FormalEVM.Request
"""


def check(source, package, folder):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(folder), str(ROOT / ".lake/build/lib/lean")]))
    init, runtime, fragment = (bytes.fromhex(package[f"{k}.hex"].strip().removeprefix("0x"))
                               for k in ("creation", "runtime", "inline"))
    if not init or not runtime or not fragment:
        raise ValueError("Empty code")
    (folder / "Certificate.lean").write_text(package["Certificate.lean"])
    (folder / "Request.lean").write_text(obligation(source, init, runtime, fragment))
    for module in ("Certificate", "Request"):
        proc = subprocess.run(["lean", "--trust=0", f"--root={folder}", "-o",
                               folder / f"{module}.olean", folder / f"{module}.lean"],
                              env=env, cwd=ROOT, capture_output=True, text=True)
        if proc.returncode:
            raise SystemExit(proc.stdout + proc.stderr)
    match = re.findall(r"^'FormalEVM.Request.delivered' depends on axioms: \[([^\]]*)\]$",
                       proc.stdout, re.M)
    if len(match) != 1 or set(match[0].split(", ")) - ALLOWED:
        raise SystemExit("Unexpected axioms in delivery proof\n" + proc.stdout)
    emitted = re.findall(r"^ABI (.*)$", proc.stdout, re.M)
    if len(emitted) != 1:
        raise SystemExit("Missing or ambiguous ABI")
    abi = json.loads(emitted[0])
    if "abi.json" in package and json.loads(package["abi.json"]) != abi:
        raise SystemExit("ABI differs from the independent specification")
    replay = subprocess.run(["leanchecker", "-v", "Certificate", "Request"], cwd=ROOT,
                            env=env, capture_output=True, text=True)
    seen = re.findall(r"^replaying (\S+)$", replay.stdout, re.M)
    if replay.returncode or sorted(seen) != ["Certificate", "Request"]:
        raise SystemExit("Replay failed\n" + replay.stdout + replay.stderr)
    return json.dumps(abi, indent=2, sort_keys=True) + "\n"


def read(folder):
    return {file: (folder / file).read_text()
            for file in ("creation.hex", "runtime.hex", "inline.hex", "Certificate.lean", "abi.json")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        check(args.source.read_text(), read(args.package), Path(tmp))
    print("Verified source, ABI, initcode, runtime, inline bytes and deployment price. Replayed Certificate and Request.")


if __name__ == "__main__":
    main()
