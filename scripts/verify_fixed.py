"""Verify a FixedToken package against a separate declaration, without loading the compiler."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(folder, *args):
    env = {**os.environ, "LEAN_NUM_THREADS": "2"} if "leanchecker" in args else None
    proc = subprocess.run(["lake", *args], cwd=folder, text=True, capture_output=True, env=env)
    if proc.returncode:
        raise SystemExit(proc.stdout + proc.stderr)
    return proc.stdout


def expected(source, name):
    # This module is checked before any generated proof is imported.
    return f"""import FormalEVM.DSL.FixedToken
import FormalEVM.DSL.Json

namespace FormalEVM.Request
open DSL.Examples
open scoped DSL.Syntax DSL.FixedToken

{source.strip()}

#eval IO.println ("ABI " ++ (DSL.abiJson {name}.abi).compress)

end FormalEVM.Request
"""


def binding(name, init, runtime):
    return f"""set_option maxRecDepth 16000 in
theorem FormalEVM.Request.{name}.delivered :
    FormalEVM.Token.Fixed.Conforms FormalEVM.Request.{name} {list(init)} {list(runtime)} :=
  FormalEVM.{name}.conforms

#print axioms FormalEVM.Request.{name}.delivered
"""


def unique(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("Duplicate ABI key")
    return obj


def check(source, package, folder):
    match = re.match(r"\s*contract\s+([A-Z][A-Za-z0-9_]*)\s+is\s+FixedToken\s*\{", source)
    if not match:
        raise ValueError("Expected a FixedToken declaration")
    name = match[1]
    lib = "Fixed" + name
    init, runtime = [bytes.fromhex((package / f"{k}.hex").read_text().strip().removeprefix("0x"))
                     for k in ("creation", "runtime")]
    if not init or not runtime:
        raise ValueError("Empty code")
    (folder / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    (folder / "lakefile.toml").write_text(f"""name = "fixed-{name}"
defaultTargets = ["{lib}"]

[[lean_lib]]
name = "{lib}"

[[require]]
name = "formal-evm"
path = {json.dumps(os.path.relpath(ROOT, folder))}
""")
    (folder / lib).mkdir(exist_ok=True)
    request = folder / lib / "Expected.lean"
    request.write_text(expected(source, name))
    run(folder, "build", lib + ".Expected")
    output = run(folder, "env", "lean", "--trust=0", str(request.resolve()))
    [abi] = re.findall(r"^ABI (.*)$", output, re.M)
    # JSON numbers and Booleans compare equal in Python. Compare their canonical encodings.
    delivered = json.loads((package / "abi.json").read_text(), object_pairs_hook=unique)
    if json.dumps(delivered, sort_keys=True) != json.dumps(json.loads(abi), sort_keys=True):
        raise SystemExit("ABI differs from the independent specification")
    modules = {lib, lib + ".Expected"}
    proofs = package / lib
    for file in [proofs / "Bridge.lean", *proofs.glob("VM/*.lean"), *proofs.glob("Spec/*.lean")]:
        path = file.relative_to(package)
        target = folder / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(file.read_bytes())
        modules.add(".".join(path.with_suffix("").parts))
    # No package-supplied Lake configuration, entry point, cached object or manifest is used.
    main = folder / (lib + ".lean")
    main.write_text(f"import {lib}.Expected\nimport {lib}.Bridge\nimport FormalEVM.Token.Fixed\n\n"
                    + binding(name, init, runtime))
    print(f"Checking {lib} with the independent ABI and two literal byte strings", flush=True)
    run(folder, "build")
    out = run(folder, "env", "lean", "--trust=0", str(main.resolve()))
    roots = re.findall(r"^'FormalEVM\.Request\." + name +
                       r"\.delivered' depends on axioms: \[([^\]]*)\]$", out, re.M)
    if len(roots) != 1 or set(roots[0].split(", ")) - ALLOWED:
        raise SystemExit("Unexpected axioms in delivery proof\n" + out)
    replay = run(folder, "env", "leanchecker", "-v", lib)
    seen = re.findall(r"^replaying (\S+)$", replay, re.M)
    if sorted(seen) != sorted(modules):
        raise SystemExit(f"Unexpected replay coverage: {seen}")
    print(f"Verified source, ABI, creation and runtime. Replayed {len(modules)} modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        check(args.source.read_text(), args.package, Path(temp))
