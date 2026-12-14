"""Compile and certify a scalar or per-account contract with a getter and a unary update."""
import json
import re

import binary_source
import formula
import inline
import prove
import verify_cell


def producer(source):
    """Parse the input bytes, invert the state binding, and plan the two-word expression."""
    return f"""import FormalEVM.DSL.CellSource
import FormalEVM.DSL.Account
import FormalEVM.IR.Formula
open FormalEVM
{formula.BYTES}

def main : IO Unit := do
{binary_source.load(source, "CellSource")}
  let keyed := !c.fields.isEmpty
  let [slot] := (if keyed then c.fields else c.scalars) | throw (IO.userError "expected one Nat state variable")
  let [getter,update] := c.methods | throw (IO.userError "expected a view followed by an update")
  let some e := (if keyed then DSL.Account.unbind slot update.result else DSL.Cell.unbind slot update.result)
    | throw (IO.userError "unsupported expression in update")
  let guarded := update.body.length == (if keyed then 4 else 3)
  let ok := if keyed then decide (DSL.Account.Shape c slot getter.name update.name e guarded)
            else decide (DSL.Cell.Shape c slot getter.name update.name e guarded)
  unless ok do
    throw (IO.userError "expected a getter and a single write of the returned expression")
  let some p := IR.Formula.plan e
    | throw (IO.userError "unsupported formula or an intermediate result needs a wider representation")
  IO.println ("KEYED " ++ toString keyed)
  IO.println ("SLOT " ++ slot)
  IO.println ("VIEW " ++ getter.name)
  IO.println ("UPDATE " ++ update.name)
  IO.println ("READSIG " ++ toString (EVM.methodID getter.toSignature.canonical))
  IO.println ("WRITESIG " ++ toString (EVM.methodID update.toSignature.canonical))
  IO.println ("GUARDED " ++ toString guarded)
  IO.println ("RANGE " ++ p.asOperand.getD "unknown")
  if !guarded && p.asOperand.isNone then
    let some (mixed,ops,proof) := IR.Formula.deferred e
      | throw (IO.userError "no plan distinguishes partial expressions from ABI overflow")
    IO.println ("MODE " ++ (if mixed then "mixed" else "deferred"))
    IO.println ("PROOF " ++ proof)
    IO.println ("BODY " ++ bytes (IR.emit ops))
  else
    IO.println ("MODE " ++ (if p.checked then "checked" else "plain"))
    IO.println ("PROOF " ++ p.hint)
    IO.println ("BODY " ++ bytes (IR.emit p.ops))
"""


def linker(layout, read, update, fragment):
    root, flag, _ = verify_cell.profile(layout)
    module = {"Proof.Account.Deferred": "Paths", "Proof.Account.Early": "Backend"}.get(root, "Code")
    return f"""import FormalEVM.IR
import FormalEVM.{root}.{module}
open FormalEVM
{formula.BYTES}

def main : IO Unit := do
  let rt := {root}.runtime{flag} {read} {update} {list(fragment)}
  unless rt.length < 256 do throw (IO.userError "runtime exceeds the short initcode layout")
  IO.println ("CODE " ++ bytes rt)
  IO.println ("INIT " ++ bytes (IR.initcode rt))
"""


def outputs(file, src, names):
    file.write_text(src)
    out = formula.lean("--run", file)
    values = {}
    for key in names.split():
        hits = re.findall(rf"^{key} (.+)$", out, re.M)
        if len(hits) != 1:
            raise SystemExit(f"Missing or ambiguous {key} in {file.name}")
        values[key] = hits[0]
    return values


def certificate(name, source, plan, local, rt, init, meter):
    slot, getter, update = (plan[key] for key in ("SLOT", "VIEW", "UPDATE"))
    guarded = plan["GUARDED"]
    root, flag, _ = verify_cell.profile(meter["layout"])
    specialization = f" (plain :={flag})" if flag else ""
    automatic, precision = "", ""
    account = root.startswith("Proof.Account")
    model, module, wire = verify_cell.interface(root)
    extra = ""
    if account and root.endswith(".Deferred"):
        specialization = f" (mixed :={flag})"
        extra = "rfl "
    elif account and root.endswith(".Early"):
        specialization = f" (fused :={flag})"
        extra = "rfl "
    elif account:
        extra = "precision "
        if guarded == "true":
            proof = "DSL.Account.guardedPrecise shape"
        elif meter["layout"] == "account-plain":
            proof = "Proof.Account.plainPrecise (m := method) shape inlined"
        else:
            proof = f'Proof.Account.bounded shape (fun i => ⟨_,_,{plan["RANGE"]}⟩)'
        precision = f"""theorem precision : DSL.Account.Precise Examples.{name} :=
  {proof}

"""
    elif root.endswith(".Deferred"):
        compact, mixed = flag.split()
        specialization = f" (compact := {compact}) (mixed := {mixed})"
    elif guarded == "false" and meter["layout"] != "plain":
        automatic = "import FormalEVM.Proof.Cell.Automatic\n"
        precision = f"""
theorem precision : DSL.Cell.Precise Examples.{name} :=
  Proof.Cell.bounded shape (fun i => ⟨_,_,{plan["RANGE"]}⟩)
"""
    return f"""{automatic}import FormalEVM.{root}.{module}
import FormalEVM.Proof.Relocate
import FormalEVM.Proof.Guarded
import FormalEVM.Proof.Average
import FormalEVM.DSL.CellSource

{source}
namespace FormalEVM.Certificates.{name}
open EVM Proof
set_option maxRecDepth 8000

def slot := "{slot}"
def viewName := "{getter}"
def updateName := "{update}"
def guarded := {guarded}

def expression := DSL.{model}.unbind slot (Examples.{name}.methods[1]'(by decide +kernel)).result

def method : DSL.Method :=
  {{name := "binary", inputs := [.uint,.uint], output := .uint, mutability := .pure,
    result := expression.get (by decide +kernel)}}

theorem shape : DSL.{model}.Shape Examples.{name} slot viewName updateName method.result guarded :=
  by decide +kernel

end FormalEVM.Certificates.{name}
{local}
namespace FormalEVM.Certificates.{name}
open EVM Proof
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def rt : Bytes := {list(rt)}
def init : Bytes := {list(init)}

{prove.boot_proof(len(rt))}

theorem readID : methodID (viewName ++ "{wire}") = {meter["readSelector"]} :=
  by decide +kernel

theorem updateID : methodID (updateName ++ "(uint256)") = {meter["updateSelector"]} :=
  by decide +kernel

{precision if account else ""}theorem certified : {root}.Certified{flag} Examples.{name} init rt
    {meter["creationIntrinsic"]} {meter["deployment"]} {meter["inlineGas"]} :=
  {root}.certify{specialization} (m := method) (fragment := fragment) (slot := slot)
    (viewName := viewName) (updateName := updateName) (guarded := guarded)
    (readSelector := {meter["readSelector"]}) (updateSelector := {meter["updateSelector"]})
    shape {extra}inlined ⟨readID.symm, updateID.symm, by decide +kernel⟩ creation (by decide +kernel)
{"" if account else precision}
end FormalEVM.Certificates.{name}
"""


def checked(body, folder, *, compact=True):
    name = verify_cell.contract(body)
    source = binary_source.unit(body, "CellSource")
    plan = outputs(folder / "Plan.lean", producer(body),
                   "KEYED SLOT VIEW UPDATE READSIG WRITESIG GUARDED MODE PROOF BODY RANGE")
    if any(not re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", plan[key]) for key in ("SLOT", "VIEW", "UPDATE")):
        raise SystemExit("Unsupported slot or method name")
    read, update = int(plan["READSIG"]), int(plan["WRITESIG"])
    if read == update:
        raise SystemExit("Colliding ABI selectors")
    plain = plan["MODE"] == "plain"
    # A selector ending in zero may equal a zero-padded short input.
    # The standard dispatcher checks the getter's minimum length explicitly.
    keyed = plan["KEYED"] == "true"
    short = bool(keyed or (compact and read % 256))
    mode = plan["MODE"]
    deferred = None
    if mode in ("deferred", "mixed"):
        layout = mode if short else "standard-" + mode
        deferred = mode == "mixed"
    else:
        layout = mode if short else "standard"
    if keyed:
        layout = "account-" + mode
    hint = ("InRange.finish " if plain else "") + plan["PROOF"]
    fragment, fee, peak, local, early = inline.plan(
        name, bytes.fromhex(plan["BODY"]), plain, hint, tight=short, deferred=deferred, optimize=True, keyed=keyed,
        fused=keyed and compact)
    if early:
        layout = "account-fused" if compact else "account-early"
    code = outputs(folder / "Link.lean", linker(layout, read, update, fragment), "CODE INIT")
    rt, init = (bytes.fromhex(code[key]) for key in ("CODE", "INIT"))
    base, boot, paid = prove.prices(rt, init)
    meter = {"layout": layout, "readSelector": read, "updateSelector": update, "inlineGas": fee, "inlinePeak": peak,
             "creationIntrinsic": base, "creationFrame": boot, "deployment": paid}
    package = {"Certificate.lean": certificate(name, source, plan, local, rt, init, meter),
               "runtime.hex": rt.hex()+"\n", "creation.hex": init.hex()+"\n", "inline.hex": fragment.hex()+"\n",
               "meter.json": json.dumps(meter, indent=2, sort_keys=True)+"\n"}
    package["abi.json"] = verify_cell.check(body, package, folder)
    print(f"{name}.{plan['VIEW']} 0x{read:08x}  {name}.{plan['UPDATE']} 0x{update:08x}  "
          f"init {len(init)} B  runtime {len(rt)} B  inline {len(fragment)} B/{fee} gas  deploy {paid}")
    return package


if __name__ == "__main__":
    from test_cell import reject

    formula.cli(__doc__, checked, "FormalEVM.DSL.CellSource", "FormalEVM.Proof.Cell.Certified",
                "FormalEVM.Proof.Cell.Deferred.Certified", "FormalEVM.Proof.Cell.Automatic",
                "FormalEVM.Proof.Account.Early.Backend", controls=reject,
                standard=(lambda body, folder: checked(body, folder, compact=False), "FormalEVM.DSL.CellSource",
                          "FormalEVM.Proof.Cell.Deferred.Certified", "FormalEVM.Proof.Cell.Automatic",
                          "FormalEVM.Proof.Account.Early.Backend"))
