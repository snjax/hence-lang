"""Recheck scalar or per-account bytecode, gas, arithmetic and ABI against an independent Lean DSL source."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import binary_source
import verify


contract = binary_source.name


def interface(root):
    if root.startswith("Proof.Account"):
        return "Account", "Backend", "(address)"
    return "Cell", "Certified", "()"


def profile(layout):
    if layout in ("account-plain", "account-checked"):
        flag = " true" if layout == "account-plain" else " false"
        return "Proof.Account", flag, "Proof.InlineResult" + flag
    if layout in ("account-early", "account-fused"):
        flag = " true" if layout == "account-fused" else " false"
        return "Proof.Account.Early", flag, "Proof.Account.Early.InlineInput"
    if layout in ("account-mixed", "account-deferred"):
        flag = " true" if layout == "account-mixed" else " false"
        return "Proof.Account.Deferred", flag, "Proof.Cell.Deferred.InlineLast" + flag
    if layout == "standard":
        return "Proof.Cell", "", "Proof.Inline"
    if layout in ("plain", "checked"):
        flag = " true" if layout == "plain" else " false"
        return "Proof.Cell.Tight", flag, "Proof.InlineResult" + flag
    if layout in ("mixed", "deferred", "standard-mixed", "standard-deferred"):
        compact = " false" if layout.startswith("standard-") else " true"
        mixed = " true" if layout.endswith("mixed") else " false"
        root = "Proof.Cell.Deferred"
        return root, compact + mixed, root + ".InlineLast" + mixed
    raise SystemExit("Unknown cell layout")


def obligation(source, init, runtime, fragment, meter, *, namespace="Request", proofs="Certificates", models="Examples"):
    fields = {"readSelector", "updateSelector", "inlineGas", "inlinePeak",
              "creationIntrinsic", "creationFrame", "deployment"}
    if not isinstance(meter, dict) or set(meter) != fields | {"layout"} or not all(
            type(meter[k]) is int and meter[k] >= 0 for k in fields):
        raise SystemExit("Expected exact selectors, prices and stack bound")
    root, flag, inline = profile(meter["layout"])
    schedule = f"({root}.prices{flag})" if flag else "Proof.Cell.standard"
    name = contract(source)
    read, update = meter["readSelector"], meter["updateSelector"]
    model, module, wire = interface(root)
    if model == "Account":
        state, target = "fields", f"Proof.Account.Refines {name} key {list(runtime)}"
        exits = "FormalEVM.Proof.Account.Package.exits certified"
    else:
        state, target = "scalars", f"Proof.Cell.Strict {name} {list(runtime)} key"
        exits = """FormalEVM.Proof.Cell.Package.exits certified (by
    first
    | exact .inr rfl
    | exact .inl (FormalEVM.DSL.Cell.guardedPrecise shape)
    | exact .inl (FormalEVM.Proof.Cell.plainPrecise (m := method) shape inlined)
    | exact .inl precision)"""
    expected = f"""import FormalEVM.DSL.CellSource
import FormalEVM.DSL.Json
import FormalEVM.{root}.{module}
import FormalEVM.Proof.Cell.Automatic

namespace FormalEVM.{namespace}
{binary_source.model(source, name, "CellSource")}

set_option maxRecDepth 8000

def Delivery : Prop :=
  {root}.Certified{flag} {name} {list(init)} {list(runtime)}
    {meter["creationIntrinsic"]} {meter["deployment"]} {meter["inlineGas"]} ∧
  DSL.CellSource.Translation {name}.sourceBytes {name} ∧
  (∃ key, {name}.{state} = [key] ∧ {target}
    (22113+{schedule}.updateCost+{meter["inlineGas"]})) ∧
  (∀ i gas, EVM.run {list(init)} i gas = (Proof.boot {list(runtime)} {meter["creationFrame"]} i).settle gas) ∧
  ∃ slot viewName updateName, ∃ m : DSL.Method, ∃ guarded,
    DSL.{model}.Shape {name} slot viewName updateName m.result guarded ∧
    {inline} m {list(fragment)} {meter["inlineGas"]} {meter["inlinePeak"]} ∧
    EVM.methodID (viewName ++ "{wire}") = {read} ∧
    EVM.methodID (updateName ++ "(uint256)") = {update} ∧
    {root}.runtime{flag} {read} {update} {list(fragment)} = {list(runtime)}

#eval IO.println ("ABI " ++ (DSL.abiJson {name}.abi).compress)
end FormalEVM.{namespace}
"""
    binding = f"""import Expected
import Certificate
open FormalEVM.{proofs}.{name}
set_option maxRecDepth 8000

theorem FormalEVM.{namespace}.delivered : FormalEVM.{namespace}.Delivery := by
  refine FormalEVM.DSL.BinarySource.exactSource FormalEVM.{namespace}.{name}.sourceBytes
    FormalEVM.{models}.{name}.translated ?_ ?_
  decide +kernel
  intro translated
  have exits := {exits}
  exact ⟨certified, translated, exits, creation, slot, viewName, updateName,
    method, guarded, shape, inlined,
    readID, updateID, by decide +kernel⟩

#print axioms FormalEVM.{namespace}.delivered
"""
    return expected, binding


def check(source, package, folder):
    return verify.check(source, package, folder, make_obligation=obligation)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        try:
            check(args.source.read_bytes().decode("utf-8"), verify.read(args.package), Path(tmp))
        except (OSError, ValueError) as error:
            raise SystemExit(f"Verification failed: {error}") from error
    print("Verified scalar or per-account source, ABI, initcode, runtime, inline bytes and prices. "
          "Replayed Expected, Certificate and Request.")


if __name__ == "__main__":
    main()
