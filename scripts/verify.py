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


def unique(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("Duplicate JSON key")
    return obj


def obligation(source, init, runtime, fragment, meter):
    fields = {"selector", "creationFrame", "successFrame", "revertFrame", "creationIntrinsic",
              "deployment", "inlineGas", "inlinePeak"}
    if not isinstance(meter, dict) or set(meter) != fields or not all(
            type(v) is int and v >= 0 for v in meter.values()):
        raise ValueError("Expected an exact selector, prices and stack bound")
    match = re.search(r"^\s*contract\s+([A-Za-z][A-Za-z0-9_]*)\s*\{", source, re.M)
    if not match:
        raise ValueError("Expected a contract in the independent source file")
    name = match[1]
    return f"""import FormalEVM.DSL.Syntax
import FormalEVM.DSL.Json
import FormalEVM.Proof.Deployment
import FormalEVM.Proof.Substitution

namespace FormalEVM.Request
open scoped FormalEVM.DSL.Syntax

{source.strip()}

set_option maxRecDepth 8000

def Delivery : Prop :=
  ∃ name method,
    Proof.Binary {name} name {meter['selector']} {list(init)} {list(runtime)}
      {meter['creationFrame']} {meter['successFrame']} {meter['revertFrame']} method ∧
    Proof.Deployment.Price {name} {list(init)} {list(runtime)}
      {meter['creationIntrinsic']} {meter['deployment']} ∧
    Proof.Inline method {list(fragment)} {meter['inlineGas']} {meter['inlinePeak']} ∧
    Proof.Substitution {name} name {meter['selector']} {list(runtime)} {list(fragment)}
      {meter['successFrame']} {meter['revertFrame']} {meter['inlineGas']} {meter['inlinePeak']}

#eval IO.println ("ABI " ++ (DSL.abiJson {name}.abi).compress)

end FormalEVM.Request
""", f"""import Expected
import Certificate

theorem FormalEVM.Request.delivered : FormalEVM.Request.Delivery :=
  ⟨_,_, FormalEVM.Certificates.{name}.certified, FormalEVM.Certificates.{name}.deployment,
    FormalEVM.Certificates.{name}.inlined,
    FormalEVM.Proof.Binary.substitute FormalEVM.Certificates.{name}.certified
      FormalEVM.Certificates.{name}.inlined⟩

#print axioms FormalEVM.Request.delivered
"""


def environment(folder):
    return dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(folder), str(ROOT / ".lake/build/lib/lean")]))


def compare_abi(package, abi):
    if "abi.json" in package and json.loads(package["abi.json"], object_pairs_hook=unique) != abi:
        raise SystemExit("ABI differs from the independent specification")


def check(source, package, folder, *, make_obligation=obligation):
    init, runtime, fragment = (bytes.fromhex(package[f"{k}.hex"].strip().removeprefix("0x"))
                               for k in ("creation", "runtime", "inline"))
    if not init or not runtime or not fragment:
        raise ValueError("Empty code")
    meter = json.loads(package["meter.json"], object_pairs_hook=unique)
    expected, binding = make_obligation(source, init, runtime, fragment, meter)
    return replay(package, folder, expected, binding)


def replay(package, folder, expected, binding):
    env = environment(folder)
    (folder / "Certificate.lean").write_text(package["Certificate.lean"])
    (folder / "Expected.lean").write_text(expected)
    (folder / "Request.lean").write_text(binding)
    modules = ["Expected", "Certificate", "Request"]
    for module in modules:
        proc = subprocess.run(["lean", "--trust=0", f"--root={folder}", "-o",
                               folder / f"{module}.olean", folder / f"{module}.lean"],
                              env=env, cwd=ROOT, capture_output=True, text=True)
        if proc.returncode:
            raise SystemExit(proc.stdout + proc.stderr)
        if module == "Expected":
            emitted = re.findall(r"^ABI (.*)$", proc.stdout, re.M)
    match = re.findall(r"^'FormalEVM.Request.delivered' depends on axioms: \[([^\]]*)\]$",
                       proc.stdout, re.M)
    if len(match) != 1 or set(match[0].split(", ")) - ALLOWED:
        raise SystemExit("Unexpected axioms in delivery proof\n" + proc.stdout)
    if len(emitted) != 1:
        raise SystemExit("Missing or ambiguous ABI")
    abi = json.loads(emitted[0])
    compare_abi(package, abi)
    replay = subprocess.run(["leanchecker", "-v", *modules], cwd=ROOT,
                            env=env, capture_output=True, text=True)
    seen = re.findall(r"^replaying (\S+)$", replay.stdout, re.M)
    if replay.returncode or sorted(seen) != sorted(modules):
        raise SystemExit("Replay failed\n" + replay.stdout + replay.stderr)
    return json.dumps(abi, indent=2, sort_keys=True) + "\n"


def read(folder):
    return {file: (folder / file).read_text()
            for file in ("creation.hex", "runtime.hex", "inline.hex", "meter.json", "Certificate.lean", "abi.json")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        check(args.source.read_text(), read(args.package), Path(tmp))
    print("Verified source, ABI, initcode, runtime, inline bytes and prices. Replayed Expected, Certificate and Request.")


if __name__ == "__main__":
    main()
