"""Compile one two-input expression and recheck the exact artifact in Lean.

The pure .fem input is parsed as a byte sequence in the Lean kernel.
Build candidates remain in a temporary directory until verification succeeds.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import binary_source
import prove
import verify
import inline

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"


BYTES = """def bytes (bs : EVM.Bytes) : String :=
  String.join (bs.map fun b => (if b.toNat < 16 then "0" else "") ++
    String.ofList (Nat.toDigits 16 b.toNat))"""


def producer(source, index=None):
    model = binary_source.load(source)
    if index is not None:
        if type(index) is not int or index < 0:
            raise ValueError("Expected a natural method index")
        model += f"""
  let some m := c.methods[{index}]? | throw (IO.userError "no such method")
  let c := {{c with methods := [m]}}"""
    return f"""import FormalEVM.DSL.BinarySource
import FormalEVM.IR.Formula
open FormalEVM
{BYTES}

def main : IO Unit := do
{model}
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
    name = binary_source.name(body)
    source = binary_source.unit(body)
    proposal = folder / "Proposal.lean"
    proposal.write_text(producer(body))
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


def cli(description, compile_source, *modules, standard=None, controls=None, shift=None,
        branch=None, fast=None, relative=None, previous_certificate=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true", help="reproduce an existing output directory")
    if controls:
        parser.add_argument("--controls", action="store_true", help="also test tamper rejection")
    if standard or shift or branch or fast or relative:
        layouts = parser.add_mutually_exclusive_group()
    if standard:
        layouts.add_argument("--standard", action="store_true", help="use the general ABI dispatcher")
    if shift:
        layouts.add_argument("--shift", action="store_true", help="use the original stack layout for computed jumps")
    if branch:
        layouts.add_argument("--branch", action="store_true", help="try a direct method followed by a computed jump (default)")
    if relative:
        layouts.add_argument("--relative", action="store_true", help="try a relative selector mask to shorten arithmetic refusals")
    if fast:
        layouts.add_argument("--fast", action="store_true", help="use a four-way computed jump when available")
    args = parser.parse_args()
    if branch and args.branch:
        compile_source, *modules = branch
    if relative and args.relative:
        compile_source, *modules = relative
    if fast and args.fast:
        compile_source, *modules = fast
    if standard and args.standard:
        compile_source, *modules = standard
    if shift and args.shift:
        compile_source, *modules = shift
    out = args.output or WORK / args.source.stem
    WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.Proof.Deployment", "FormalEVM.Proof.Guarded", "FormalEVM.IR.Formula",
                    "FormalEVM.DSL.BinarySource", "FormalEVM.Proof.Average", "FormalEVM.DSL.Json",
                    "FormalEVM.Proof.Relocate", "FormalEVM.Proof.Substitution", *modules], check=True, cwd=ROOT)
    with TemporaryDirectory(dir=WORK) as tmp:
        try:
            source = args.source.read_bytes().decode("utf-8")
            package = compile_source(source, Path(tmp))
        except (OSError, ValueError) as error:
            raise SystemExit(f"{args.source}: {error}") from error
        if controls and args.controls:
            controls(source, package, Path(tmp))
        if not args.check:
            out.mkdir(parents=True, exist_ok=True)
        for file, data in package.items():
            if args.check:
                actual = (out / file).read_bytes().decode()
                if actual == data:
                    continue
                if (file == "Certificate.lean" and previous_certificate and
                        actual == previous_certificate(source, Path(tmp), package,
                                                       compact=not (standard and args.standard))):
                    print("Matched the previous certificate format. Replayed the current proof.")
                else:
                    raise SystemExit(f"Stale artifact {out / file}")
            else:
                (out / file).write_text(data)


def main():
    cli(__doc__, checked)


if __name__ == "__main__":
    main()
