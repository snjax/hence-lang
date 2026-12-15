import FormalEVM.IR.Auto.Batch.Infer
import Lean.Data.Json

open FormalEVM IR.Auto Batch Timed Lean

private def printBinding (b : Binding) : Json :=
  match b.src with
  | .arg k => .arr #[toJson b.key,"arg",toJson k]
  | .caller => .arr #[toJson b.key,"sender",toJson 0]
  | .lit x => .arr #[toJson b.key,"lit",toJson x]

def FormalEVM.IR.Auto.Batch.Timed.printPlan {σ : Type} (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) : IO Unit := do
  let some (p,width) := Timed.infer ctor encode
    | throw (IO.userError "Cannot infer a local constructor from DSL")
  let pairs := if p.distinct.isEmpty then [] else [("distinct", toJson p.distinct)]
  IO.println (Json.mkObj ([
    ("width", toJson width),
    ("types", toJson (p.types.map fun t => if t == .uint then "uint" else t.abi)),
    ("bindings", toJson (p.writes.map printBinding)),
    ("nonzero", toJson p.nonzero), ("deadline", if p.timed then toJson [p.slot,p.delay] else Json.null)]
    ++ pairs)).compress
