import FormalEVM.IR.Checked.Contract
import Lean.Data.Json

open FormalEVM.DSL.Checked

private def operation : Bin → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

private def ast : Expr → Lean.Json
  | .arg i => .arr #["arg", Lean.toJson i]
  | .lit n => .arr #["lit", Lean.toJson n]
  | .bin op x y => .arr #[Lean.toJson (operation op), ast x, ast y]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one input")
  let raw ← IO.FS.readBinFile file
  match parse (raw.data.toList.map UInt8.toNat) with
  | .error e => throw (IO.userError e)
  | .ok s => IO.println (Lean.Json.mkObj [
      ("selector",Lean.toJson s.selector),
      ("arity",Lean.toJson s.names.length),
      ("ast",ast s.result)]).compress
