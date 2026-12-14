"""Verify a pure method or library against a separate byte-exact .fem source."""
import binary_source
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
    name = binary_source.name(source)
    return f"""import FormalEVM.DSL.BinarySource
import FormalEVM.DSL.Json
import FormalEVM.Proof.Deployment
import FormalEVM.Proof.Substitution

namespace FormalEVM.Request
{binary_source.model(source)}

set_option maxRecDepth 8000

def Delivery : Prop :=
  DSL.BinarySource.Translation target.sourceBytes target ∧
  ∃ name method,
    Proof.Binary target name {meter['selector']} {list(init)} {list(runtime)}
      {meter['creationFrame']} {meter['successFrame']} {meter['revertFrame']} method ∧
    Proof.Deployment.Price target {list(init)} {list(runtime)}
      {meter['creationIntrinsic']} {meter['deployment']} ∧
    Proof.Inline method {list(fragment)} {meter['inlineGas']} {meter['inlinePeak']} ∧
    Proof.Substitution target name {meter['selector']} {list(runtime)} {list(fragment)}
      {meter['successFrame']} {meter['revertFrame']} {meter['inlineGas']} {meter['inlinePeak']}

#eval IO.println ("ABI " ++ (DSL.abiJson target.abi).compress)

end FormalEVM.Request
""", f"""import Expected
import Certificate

theorem FormalEVM.Request.delivered : FormalEVM.Request.Delivery :=
  ⟨FormalEVM.Examples.{name}.translated, _,_, FormalEVM.Certificates.{name}.certified, FormalEVM.Certificates.{name}.deployment,
    FormalEVM.Certificates.{name}.inlined,
    FormalEVM.Proof.Binary.substitute FormalEVM.Certificates.{name}.certified
      FormalEVM.Certificates.{name}.inlined⟩

#print axioms FormalEVM.Request.delivered
"""


def library_obligation(source, files):
    """Only the source and the artifact fields enter the independent goal."""
    name = binary_source.name(source)
    meter = json.loads(files["meter.json"], object_pairs_hook=unique)

    def nat(n):
        if type(n) is not int or n < 0:
            raise ValueError("Expected a natural number")
        return n

    def code(key):
        return list(bytes.fromhex(files[key + ".hex"]))

    if "routing" in meter:
        route = meter["routing"]
        if nat(route["mask"]) != 48 or len(route["refusal"]) != 4:
            raise ValueError("Unknown routing policy")
        if set(route) == {"shift","mask","refusal"}:
            index = f"(.shr {nat(route['shift'])})"
        elif set(route) == {"multiplier","mask","refusal"}:
            index = f"(.mul {nat(route['multiplier'])})"
        else:
            raise ValueError("Unknown selector index")
        cost = f"(Proof.LibraryABI.cost {index} " + " ".join(str(nat(n)) for n in route['refusal']) + ")"
        policy = cost + " " + cost
    else:
        policy = f"(fun _ => {nat(meter['invalid'])}) (fun _ => {nat(meter['unknown'])})"
    rows, names = [], []
    for j, key in enumerate(meter["order"]):
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", key):
            raise ValueError("Unsupported method")
        m = meter["methods"][key]
        if type(m["plain"]) is not bool:
            raise ValueError("Expected a Boolean")
        rows.append(f"""⟨target.methods[{j}]'(by decide +kernel),{nat(m['selector'])},
      {nat(m['successFrame'])},{nat(m['revertFrame'])},{code('inline-'+key)},
      {str(m['plain']).lower()},{nat(m['inlineGas'])},{nat(m['inlinePeak'])}⟩""")
        names.append(f'"{key}"')
    return f"""import FormalEVM.DSL.BinarySource
import FormalEVM.DSL.Json
import FormalEVM.Proof.LibraryHash

namespace FormalEVM.Request
{binary_source.model(source)}

set_option maxRecDepth 12000

def Delivery : Prop :=
  DSL.BinarySource.Translation target.sourceBytes target ∧
  (target.methods.map (·.name) = [{','.join(names)}]) ∧
  (∀ i gas, EVM.run {code("creation")} i gas =
    (Proof.boot {code("runtime")} {nat(meter['creationFrame'])} i).settle gas) ∧
  Proof.LibraryABI.Certified target {code("creation")} {code("runtime")}
    {nat(meter['creationIntrinsic'])} {nat(meter['deployment'])}
    {policy} [{','.join(rows)}]

#eval IO.println ("ABI " ++ (DSL.abiJson target.abi).compress)
end FormalEVM.Request
""", f"""import Expected
import Certificate

set_option maxRecDepth 12000
theorem FormalEVM.Request.delivered : FormalEVM.Request.Delivery :=
  ⟨FormalEVM.Examples.{name}.translated, rfl,FormalEVM.Certificates.{name}.creation,FormalEVM.Certificates.{name}.certified⟩

#print axioms FormalEVM.Request.delivered
"""


def environment(folder):
    return dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(folder), str(ROOT / ".lake/build/lib/lean")]))


def compare_abi(package, abi):
    if "abi.json" in package and json.loads(package["abi.json"], object_pairs_hook=unique) != abi:
        raise SystemExit("ABI differs from the independent specification")


def check(source, package, folder, *, make_obligation=obligation):
    if make_obligation is obligation and "inline.hex" not in package:
        return replay(package, folder, *library_obligation(source, package))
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
    names = ["creation.hex", "runtime.hex", "meter.json", "Certificate.lean", "abi.json"]
    fields = json.loads((folder / "meter.json").read_bytes(), object_pairs_hook=unique)
    if "methods" in fields:
        for key in fields["order"]:
            if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", key):
                raise ValueError("Unsupported method name")
            names.append(f"inline-{key}.hex")
    else:
        names.append("inline.hex")
    return {file: (folder / file).read_text() for file in names}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        check(args.source.read_bytes().decode("utf-8"), read(args.package), Path(tmp))
    print("Verified source, ABI, initcode, runtime, inline bytes and prices. Replayed Expected, Certificate and Request.")


if __name__ == "__main__":
    main()
