"""Recheck one-slot bytecode, gas, arithmetic and ABI against an independent Lean DSL source."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import verify


def contract(source):
    match = re.search(r"^\s*contract\s+([A-Za-z][a-zA-Z0-9_]*)\s*\{", source, re.M)
    if not match:
        raise SystemExit("Expected contract Name { ... }")
    return match[1]


def profile(layout):
    if layout == "standard":
        return "Proof.Cell", "", "Proof.Inline"
    if layout in ("plain", "checked"):
        flag = " true" if layout == "plain" else " false"
        return "Proof.Cell.Tight", flag, "Proof.InlineResult" + flag
    raise SystemExit("Unknown cell layout")


def obligation(source, init, runtime, fragment, meter):
    fields = {"readSelector", "updateSelector", "inlineGas", "inlinePeak",
              "creationIntrinsic", "creationFrame", "deployment"}
    if not isinstance(meter, dict) or set(meter) != fields | {"layout"} or not all(
            type(meter[k]) is int and meter[k] >= 0 for k in fields):
        raise SystemExit("Expected exact selectors, prices and stack bound")
    root, flag, inline = profile(meter["layout"])
    name = contract(source)
    read, update = meter["readSelector"], meter["updateSelector"]
    expected = f"""import FormalEVM.DSL.Syntax
import FormalEVM.DSL.Json
import FormalEVM.{root}.Certified

namespace FormalEVM.Request
open scoped FormalEVM.DSL.Syntax
{source.strip()}

set_option maxRecDepth 8000

def Delivery : Prop :=
  {root}.Certified{flag} {name} {list(init)} {list(runtime)}
    {meter["creationIntrinsic"]} {meter["deployment"]} {meter["inlineGas"]} ∧
  (∀ i gas, EVM.run {list(init)} i gas = (Proof.boot {list(runtime)} {meter["creationFrame"]} i).settle gas) ∧
  ∃ slot viewName updateName, ∃ m : DSL.Method, ∃ guarded,
    DSL.Cell.Shape {name} slot viewName updateName m.result guarded ∧
    {inline} m {list(fragment)} {meter["inlineGas"]} {meter["inlinePeak"]} ∧
    EVM.methodID (viewName ++ "()") = {read} ∧
    EVM.methodID (updateName ++ "(uint256)") = {update} ∧
    {root}.runtime{flag} {read} {update} {list(fragment)} = {list(runtime)}

#eval IO.println ("ABI " ++ (DSL.abiJson {name}.abi).compress)
end FormalEVM.Request
"""
    binding = f"""import Expected
import Certificate
open FormalEVM.Certificates.{name}
set_option maxRecDepth 8000

theorem FormalEVM.Request.delivered : FormalEVM.Request.Delivery :=
  ⟨certified, creation, slot, viewName, updateName, method, guarded, shape, inlined,
    readID, updateID, by decide +kernel⟩

#print axioms FormalEVM.Request.delivered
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
        check(args.source.read_text(), verify.read(args.package), Path(tmp))
    print("Verified one-slot source, ABI, initcode, runtime, inline bytes and prices. "
          "Replayed Expected, Certificate and Request.")


if __name__ == "__main__":
    main()
