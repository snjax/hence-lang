import FormalEVM.IR.Checked.Contract
import FormalEVM.DSL.Checked.Solver
import Lean.Data.Json

open FormalEVM.DSL.Checked

private def operation : Bin → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

private def ast : Expr → Lean.Json
  | .arg i => .arr #["arg", Lean.toJson i]
  | .lit n => .arr #["lit", Lean.toJson n]
  | .bin op x y => .arr #[Lean.toJson (operation op), ast x, ast y]
  | .test .eq x y => .arr #["eq", ast x, ast y]
  | .test .lt x y => .arr #["lt", ast x, ast y]

private def output (s : Source) (extra : List (String × Lean.Json) := []) : IO Unit :=
  IO.println (Lean.Json.mkObj ([
    ("selector",Lean.toJson s.selector),
    ("arity",Lean.toJson s.names.length),
    ("ast",ast s.result)] ++ extra)).compress

def describeBytes (raw : List Nat) (mode : List String) : IO Unit := do
  match mode with
  | [] =>
    match parse raw with
    | .error e => throw (IO.userError e)
    | .ok s => output s
  | ["solver"] =>
    match Solver.parse raw with
    | .error e => throw (IO.userError e)
    | .ok s => output s.toSource [("limit",Lean.toJson s.limit),("epsilon",Lean.toJson s.epsilon)]
  | _ => throw (IO.userError "invalid mode")

def main (args : List String) : IO Unit := do
  let file :: mode := args | throw (IO.userError "expected one input")
  let raw := (← IO.FS.readBinFile file).data.toList.map UInt8.toNat
  describeBytes raw mode
