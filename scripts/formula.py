"""Compile one two-input expression and recheck the exact artifact in Lean.

The source is trusted Lean DSL, as for other Lean files in this repository.
Build candidates remain in a temporary directory until verification succeeds.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import prove
import verify
import inline

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"


def unit(body):
    return ("namespace FormalEVM.Examples\nopen scoped FormalEVM.DSL.Syntax\n\n"
            + body.strip() + "\n\nend FormalEVM.Examples\n")


BYTES = """def bytes (bs : EVM.Bytes) : String :=
  String.join (bs.map fun b => (if b.toNat < 16 then "0" else "") ++
    String.ofList (Nat.toDigits 16 b.toNat))"""


def producer(name, source):
    return f"""import FormalEVM.DSL.Syntax
import FormalEVM.IR.Formula
{source}
open FormalEVM
{BYTES}

def main : IO Unit := do
  let c := Examples.{name}
  let some (m,p) := IR.Formula.propose c
    | throw (IO.userError "unsupported formula or an intermediate result needs a wider representation")
  let sig := EVM.methodID m.toSignature.canonical
  let some bundle := IR.Formula.compile c (UInt32.ofNat sig)
    | throw (IO.userError "runtime exceeds the short-jump layout")
  IO.println ("METHOD " ++ m.name)
  IO.println ("SIG " ++ toString sig)
  IO.println ("MODE " ++ (if p.checked then "checked" else "plain"))
  IO.println ("PROOF " ++ p.hint)
  IO.println ("BODY " ++ bytes (IR.emit p.ops))
  IO.println ("CODE " ++ bytes bundle.code)
  IO.println ("INIT " ++ bytes bundle.creation)
"""


def lean(*args):
    result = subprocess.run(["lake", "env", "lean", "--trust=0", *args], cwd=ROOT,
                            text=True, capture_output=True)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    return result.stdout


def checked(body, folder):
    match = re.search(r"^\s*contract\s+([a-zA-Z][a-zA-Z0-9_]*)\s*\{", body, re.M)
    if not match:
        raise SystemExit("Expected contract Name { ... }")
    name = match[1]
    source = unit(body)
    proposal = folder / "Proposal.lean"
    proposal.write_text(producer(name, source))
    values = dict(re.findall(r"^(METHOD|SIG|MODE|PROOF|CODE|INIT|BODY) (.+)$",
                             lean("--run", proposal), re.M))
    key = values["METHOD"]
    if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", key):
        raise SystemExit("Unsupported ABI method name")
    sig = f"0x{int(values['SIG']):08x}"
    runtime, init = (bytes.fromhex(values[k]) for k in ("CODE", "INIT"))
    plain = values["MODE"] == "plain"
    hint = ("InRange.finish " if plain else "") + values["PROOF"]
    proof = prove.render(name, key, sig, hint, runtime, init, source=source, plain=plain)
    fragment, fee, peak, local = inline.render(name, bytes.fromhex(values["BODY"]), plain, hint, optimize=True)
    proof = "import FormalEVM.Proof.Relocate\n" + proof + local
    root = f"FormalEVM.Certificates.{name}.certified"
    proof = proof.replace("import FormalEVM.Proof.Binary", "import FormalEVM.Proof.Deployment", 1)
    base, boot, price = prove.prices(runtime, init)
    paid = prove.prefix(runtime)[1]
    meter = {"creationFrame": boot, "creationIntrinsic": base, "deployment": price,
             "successFrame": paid+23, "revertFrame": paid+15, "inlineGas": fee,
             "inlinePeak": peak, "selector": int(sig, 16)}
    proof += f"""
namespace FormalEVM.Certificates.{name}

theorem deployment : Proof.Deployment.Price Examples.{name} init rt {base} {price} :=
  Proof.Deployment.derived certified (by decide +kernel)

end FormalEVM.Certificates.{name}

#print axioms {root}
#print axioms FormalEVM.Certificates.{name}.deployment
"""
    package = {"Certificate.lean": proof, "runtime.hex": runtime.hex()+"\n", "creation.hex": init.hex()+"\n",
               "inline.hex": fragment.hex()+"\n", "meter.json": json.dumps(meter, indent=2, sort_keys=True)+"\n"}
    package["abi.json"] = verify.check(body, package, folder)
    print(f"{name}.{key} {sig}  init {len(init)} B  runtime {len(runtime)} B  "
          f"inline {len(fragment)} B/{fee} gas  success {paid+23}  revert {paid+15}  deploy {price}  {values['MODE']}  {root}")
    return package


def cli(description, compile_source, *modules, standard=None, controls=None, shift=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true", help="reproduce an existing output directory")
    if controls:
        parser.add_argument("--controls", action="store_true", help="also test tamper rejection")
    if standard or shift:
        layouts = parser.add_mutually_exclusive_group()
    if standard:
        layouts.add_argument("--standard", action="store_true", help="use the general ABI dispatcher")
    if shift:
        layouts.add_argument("--shift", action="store_true", help="use the original stack layout for computed jumps")
    args = parser.parse_args()
    if standard and args.standard:
        compile_source, *modules = standard
    if shift and args.shift:
        compile_source, *modules = shift
    out = args.output or WORK / args.source.stem
    WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.Proof.Deployment", "FormalEVM.Proof.Guarded", "FormalEVM.IR.Formula",
                    "FormalEVM.DSL.Syntax", "FormalEVM.Proof.Average", "FormalEVM.DSL.Json",
                    "FormalEVM.Proof.Relocate", "FormalEVM.Proof.Substitution", *modules], check=True, cwd=ROOT)
    with TemporaryDirectory(dir=WORK) as tmp:
        source = args.source.read_text()
        package = compile_source(source, Path(tmp))
        if controls and args.controls:
            controls(source, package, Path(tmp))
        if not args.check:
            out.mkdir(parents=True, exist_ok=True)
        for file, data in package.items():
            if args.check:
                if (out / file).read_text() != data:
                    raise SystemExit(f"Stale artifact {out / file}")
            else:
                (out / file).write_text(data)


def main():
    cli(__doc__, checked)


if __name__ == "__main__":
    main()
