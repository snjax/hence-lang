import FormalEVM.IR.Auto.Batch.Infer
import Lean.Data.Json

open FormalEVM IR.Auto Batch Timed Lean

private def printBinding (b : Binding) : Json :=
  match b.src with
  | .arg k => .arr #[toJson b.key,"arg",toJson k]
  | .caller => .arr #[toJson b.key,"sender",toJson 0]
  | .lit x => .arr #[toJson b.key,"lit",toJson x]

/-- Probe the creator's balance as one extra scalar in both marker runs.
Remove that temporary column before proposing the actual scalar stores.
Replay must independently establish the entire initial address table. -/
private def inferPlan {σ : Type} (ctor : DSL.Fixed.Constructor σ) (encode : σ → List Nat)
    (book : Option (σ → Nat → Nat)) : Option (Plan × Nat × Option Binding) := do
  let some balance := book | do
    let (p, width) ← Timed.infer ctor encode
    return (p, width, none)
  let probe : DSL.Fixed.Constructor (List Nat) :=
    ⟨ctor.inputs, fun msg args => do
      let created ← ctor.init msg args
      return encode created ++ [balance created msg.sender]⟩
  let (p, size) ← Timed.infer probe id
  let width := size - 1
  guard (!p.timed || p.slot < width)
  let credit := p.writes.find? (fun b => b.key == width)
  return ({p with writes := p.writes.filter (fun b => b.key < width)}, width, credit)

def FormalEVM.IR.Auto.Batch.Timed.printPlan {σ : Type} (ctor : DSL.Fixed.Constructor σ)
    (encode : σ → List Nat) (book : Option (σ → Nat → Nat) := none) : IO Unit := do
  let some (p,width,credit) := inferPlan ctor encode book
    | throw (IO.userError "Cannot infer a local constructor from DSL")
  let pairs := if p.distinct.isEmpty then [] else [("distinct", toJson p.distinct)]
  IO.println (Json.mkObj ([
    ("width", toJson width),
    ("types", toJson (p.types.map fun t => if t == .uint then "uint" else t.abi)),
    ("bindings", toJson (p.writes.map printBinding)),
    ("nonzero", toJson p.nonzero), ("deadline", if p.timed then toJson [p.slot,p.delay] else Json.null)]
    ++ pairs ++ credit.toList.map (fun b => ("credit", printBinding b)))).compress
