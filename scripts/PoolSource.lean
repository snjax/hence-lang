import Hence.DSL.PoolSource
import Hence.IR.Parameters
import Hence.EVM.Keccak
import Hence.DSL.Contracts.V1
import Hence.DSL.Contracts.Liquidity
import Hence.DSL.Contracts.Stable

open Hence.DSL

/-- Preflight only. The delivered request rechecks the equality at the
    deployment's addresses using the Lean kernel and the literal source. -/
private def expected (profile : String) (links : List Nat) : Option (Option Nat → Contract) := do
  match profile,links with
  | "V1",[pool,a,b] =>
    let cfg : Examples.V1.Links := ⟨pool,a,b⟩
    if h : cfg.valid = true then
      some fun
      | none => Examples.V1.bind cfg h
      | some n => Examples.V1.bind cfg h (netPermille := n)
    else none
  | "Liquidity",[pool,a,b] =>
    let cfg : Examples.Liquidity.Links := ⟨pool,a,b⟩
    if h : cfg.valid = true then
      some fun
      | none => Examples.Liquidity.bind cfg h
      | some n => Examples.Liquidity.bind cfg h (netPermille := n)
    else none
  | "Stable",[pool,a,b,c] =>
    let cfg : Examples.Stable.Links := ⟨pool,a,b,c⟩
    if h : cfg.valid = true then some (fun _ => Examples.Stable.bind cfg h) else none
  | _,_ => none

/-- The returned projection is a hint. The kernel rechecks the original, unprojected model. -/
private def scalarViews (base actual : Contract) : Option (Contract × List String) := do
  let (core, extra) := actual.methods.zipIdx.partition fun (m, _) => (base.method m.name).isSome
  let rows ← extra.mapM fun (m, index) => do
    let .scalar field := m.result | none
    let ty ← if actual.addresses.contains field then some Ty.address
             else if actual.scalars.contains field then some Ty.uint
             else none
    guard (m.inputs.isEmpty && m.mutability == .view && m.body.isEmpty && m.output == ty)
    let sel := Hence.EVM.methodID m.toSignature.canonical
    return s!"view {index} {m.name} {field} {ty.abi} {sel}"
  if !rows.isEmpty then
    guard (decide (actual.methods.map fun m => Hence.EVM.methodID m.toSignature.canonical).Nodup)
  return ({actual with methods := core.map Prod.fst}, rows)

private def stablePricing (actual : Contract) (links : List Nat) : Option String := do
  let [pool,a,b,c] := links | none
  let cfg : Examples.Stable.Links := ⟨pool,a,b,c⟩
  if h : cfg.valid = true then
    let (core,views) ← scalarViews (Examples.Stable.bind cfg h) actual
    let some [fee,admin,rate,slope] := Hence.IR.Parameters.infer core 4 (fun v =>
      Examples.Stable.bind cfg h (v 0) (v 1) (v 2) (v 3)) | none
    if fee < 2 || admin < 2 then
      return "error Stable pricing needs fee and admin divisors ≥ 2 for strict retention"
    if fee > 65535 || admin > 255 || rate < 512 || rate > 24856 ||
        rate % 2 != 0 || slope + 1 != rate then
      return "error unsupported Stable arithmetic layout or curve coefficients"
    return String.intercalate " " (s!"ok stable {fee} {admin} {rate}" :: views)
  else none

private def check (profile : String) (raw : ByteArray) (links : List Nat) : String :=
  match PoolSource.parseWithRate (raw.data.toList.map UInt8.toNat) links with
  | .error e => "error " ++ e
  | .ok (actual,rate) => Id.run do
    let some build := expected profile links | return "error unsupported profile or links"
    let declaration := build rate
    if actual == declaration then
      return match rate with
      | some n => "ok " ++ toString n
      | none => "ok"
    else
      if profile == "Stable" && rate.isNone then
        if let some result := stablePricing actual links then return result
      else if rate.isNone then
        -- Never override an explicit constant when its value disagrees with the model.
        if let some [n] := Hence.IR.Parameters.infer actual 1 (fun v => build (some (v 0))) then
          if !PoolSource.supportedRate n then return "error netPermille must be between 343 and 999"
          return s!"ok inferred {n}"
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
