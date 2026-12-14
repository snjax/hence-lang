import FormalEVM.DSL.PoolSource
import FormalEVM.DSL.Contracts.V1
import FormalEVM.DSL.Contracts.Liquidity
import FormalEVM.DSL.Contracts.Stable

open FormalEVM.DSL

/-- Preflight only. The delivered request rechecks the equality at the
    deployment's addresses using the Lean kernel and the literal source. -/
private def expected (profile : String) (links : List Nat) (rate : Option Nat) : Option Contract := do
  match profile,links with
  | "V1",[pool,a,b] =>
    let cfg : Examples.V1.Links := ⟨pool,a,b⟩
    if h : cfg.valid = true then
      match rate with
      | none => some (Examples.V1.bind cfg h)
      | some n => some (Examples.V1.bind cfg h (netPermille := n))
    else none
  | "Liquidity",[pool,a,b] =>
    let cfg : Examples.Liquidity.Links := ⟨pool,a,b⟩
    if h : cfg.valid = true then
      match rate with
      | none => some (Examples.Liquidity.bind cfg h)
      | some n => some (Examples.Liquidity.bind cfg h (netPermille := n))
    else none
  | "Stable",[pool,a,b,c] =>
    let cfg : Examples.Stable.Links := ⟨pool,a,b,c⟩
    if h : cfg.valid = true then some (Examples.Stable.bind cfg h) else none
  | _,_ => none

private def check (profile : String) (raw : ByteArray) (links : List Nat) : String :=
  match PoolSource.parseWithRate (raw.data.toList.map UInt8.toNat) links with
  | .error e => "error " ++ e
  | .ok (actual,rate) => Id.run do
    let some declaration := expected profile links rate | return "error unsupported profile or links"
    if actual == declaration then
      return match rate with
      | some n => "ok " ++ toString n
      | none => "ok"
    else
      let methods := declaration.methods.filter (fun (m : Method) => actual.method m.name != some m)
      let detail := if methods.isEmpty then "schema, ABI, invariants or method order"
                    else String.intercalate ", " (methods.map fun m => m.name)
      return "error contract differs from verified " ++ declaration.name ++ " in " ++ detail

def main (args : List String) : IO Unit := do
  let profile :: more := args | throw (IO.userError "missing links")
  let (values, paths) := more.splitAt (if profile == "Stable" then 4 else 3)
  let links := values.filterMap String.toNat?
  for path in paths do
    IO.println (check profile (← IO.FS.readBinFile path) links)
