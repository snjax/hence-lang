"""Compile and replay Fixed getters at the local Ledger storage layout.

Input is trusted Lean. Declare a State record, Fixed methods and their normal
ABI types. The record's total : Nat and balance : Nat → Nat fields are stored
at slots 1 and 2 + owner. Field names can be configured. Method names, aliases
and order come from the API. Only exact projections are accepted by Lean.

This produces a runtime for already represented state, with no constructor.
Example usage with the interface from test_fixed_accounts.py:

    python3 scripts/fixed_accounts.py build Shares.lean out/shares
    python3 scripts/fixed_accounts.py verify Shares.lean out/shares
"""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import verify

sys.path.insert(0, str(verify.ROOT))
from backend import fixed, fixed_update_image, fixed_updates, generate, lift

MODULES = ("FormalEVM.IR.Auto.Batch.Accounts", "FormalEVM.DSL.Fixed.Syntax", "FormalEVM.DSL.Fixed.Json")
FILES = ("runtime.hex", "Certificate.lean", "abi.json")


def source(path, total="total", balance="balance"):
    ns = path.stem
    if path.suffix != ".lean" or any("." in part for part in (ns, total, balance)):
        raise ValueError("expected Namespace.lean with simple field names")
    fixed.validate_names(ns, total, balance)
    imports = "".join(f"import {m}\n" for m in MODULES)
    return imports + path.read_text() + f"""
namespace FormalEVM.Request
open EVM DSL.Fixed IR IR.Auto IR.Auto.Batch
set_option maxRecDepth 32000
abbrev methods := _root_.{ns}.methods
def columns : Accounts.Columns _root_.{ns}.State :=
  ⟨_root_.{ns}.State.{total}, _root_.{ns}.State.{balance}⟩
def fields := (methods.map Accounts.propose).map (Accounts.field columns)
def abi : Interface := ⟨[], methods.map Endpoint.header, []⟩
def publicABI := Lean.toJson (abi.methods.map Header.json)
end FormalEVM.Request
"""


def infer(model):
    helpers = "\n".join("section\n" + "\n".join(
        line for line in path.read_text().splitlines() if not line.startswith("import "))
        + "\nend\n" for path in (fixed.DRIVER, fixed.GETTERS))
    request = model + helpers + """
namespace FormalEVM.Request
#eval abi.catalogue
#eval IR.Auto.Surface.getters fields
#eval IO.println publicABI.compress
end FormalEVM.Request
"""
    raw = fixed._lake("env", "lean", "--stdin", source=request)
    catalogue, rows, abi = map(json.loads, raw.splitlines()[-3:])
    methods, _ = fixed.catalogue(catalogue)
    if not methods:
        raise ValueError("expected at least one Fixed getter")
    return methods, fixed.Getters.parse(rows), abi


def certificate(image):
    entries = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, _, _ in image.arms)
    widths = [size for _, _, _, size in image.arms]
    tags = [tag for tag, _, _, _ in image.arms]
    traces = ",\n".join(lift.trace(image.code, pc) for pc in image.body_pc)
    return f"""import Expected
namespace FormalEVM.Request
open EVM DSL.Fixed IR IR.Auto IR.Auto.Batch
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
def router : Bucket.Plan := {{ {image.routing}, methods := [{entries}], fallback := none }}
def rows : List FixedEntry.Row := router.methods.zip {widths}
def traces : List WP.Trace := [{traces}]
def tags : List Nat := {tags}
theorem destinations : jumpdests code = {generate.jumpdests(image.code)} := by decide +kernel
theorem wired : methods.map (fun d => FixedEntry.tag d.header) = tags := by decide +kernel
theorem entries : FixedEntry.Checked code router (methods.map Endpoint.header) rows := by
  refine ⟨by verify_gated_router destinations, rfl, by decide +kernel, ?_, by decide +kernel⟩
  exact Batch.Views.wireSizes wired (by decide +kernel)
theorem certified : Delivery :=
  Accounts.certify (ts := traces) (tags := tags) entries destinations
    (by verify_read_paths) (by replay_reads) wired rfl
end FormalEVM.Request
"""


def emit(methods, getters, abi):
    image = fixed_update_image.compile_runtime(fixed_updates.Updates([]), getters=getters, methods=methods)
    return {"runtime.hex": image.code.hex() + "\n", "Certificate.lean": certificate(image),
            "abi.json": json.dumps(abi, indent=2) + "\n"}


def check(model, files):
    code = bytes.fromhex(files["runtime.hex"].strip().removeprefix("0x"))
    expected = model + f"""
namespace FormalEVM.Request
def code : EVM.Bytes := {list(code)}
def Delivery : Prop := IR.Auto.Batch.Accounts.Certified columns code methods
#eval IO.println ("ABI " ++ publicABI.compress)
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
theorem delivered : Delivery := certified
#print axioms delivered
end FormalEVM.Request
"""
    with TemporaryDirectory() as tmp:
        verify.replay(files, Path(tmp), expected, binding)
    return len(code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "verify"))
    parser.add_argument("source", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--total", default="total", help="name of the total supply field")
    parser.add_argument("--balance", default="balance", help="name of the balance function field")
    args = parser.parse_args()
    fixed._lake("build", *MODULES)
    model = source(args.source, args.total, args.balance)
    if args.action == "build":
        files = emit(*infer(model))
    else:
        files = {key: (args.directory / key).read_text() for key in FILES}
    size = check(model, files)
    if args.action == "build":
        args.directory.mkdir(parents=True, exist_ok=False)
        for key, value in files.items():
            (args.directory / key).write_text(value)
    print(f"Verified {size} runtime bytes for local Ledger getters. Requires Accounts.Ready, no constructor.")


if __name__ == "__main__":
    main()
