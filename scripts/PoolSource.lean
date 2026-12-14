import FormalEVM.DSL.PoolSource
import FormalEVM.DSL.Contracts.V1
import FormalEVM.DSL.Contracts.Liquidity

open FormalEVM.DSL

/-- Preflight only. The delivered request rechecks the equality at the
    deployment's addresses using the Lean kernel and the literal source. -/
private def expected (profile : String) (pool a b : Nat) : Option Contract := do
  match profile with
  | "V1" =>
    let cfg : Examples.V1.Links := ⟨pool,a,b⟩
    if h : cfg.valid = true then some (Examples.V1.bind cfg h) else none
  | "Liquidity" =>
    let cfg : Examples.Liquidity.Links := ⟨pool,a,b⟩
    if h : cfg.valid = true then some (Examples.Liquidity.bind cfg h) else none
  | _ => none

private def check (declaration : Contract) (raw : ByteArray) (links : List Nat) : String :=
  match PoolSource.parse (raw.data.toList.map UInt8.toNat) links with
  | .error e => "error " ++ e
  | .ok actual =>
    if actual == declaration then "ok"
    else
      let methods := declaration.methods.filter (fun (m : Method) => actual.method m.name != some m)
      let detail := if methods.isEmpty then "schema, ABI, invariants or method order"
                    else String.intercalate ", " (methods.map fun m => m.name)
      "error contract differs from verified " ++ declaration.name ++ " in " ++ detail

def main (args : List String) : IO Unit := do
  let profile :: pool :: a :: b :: paths := args | throw (IO.userError "missing links")
  let [pool,a,b] := [pool,a,b].filterMap String.toNat? | throw (IO.userError "bad links")
  let some c := expected profile pool a b | throw (IO.userError "unsupported profile or links")
  for path in paths do
    IO.println (check c (← IO.FS.readBinFile path) [pool,a,b])
