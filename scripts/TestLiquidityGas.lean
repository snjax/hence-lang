import Hence.ThreePool.LiquidityGas

namespace TestLiquidityGas
open Hence EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed IR.Auto.FrameProof
open ThreePool ThreePool.LiquidityGas DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

-- A legal LP request by the pool still fails when the account has
-- insufficient shares. The source rule alone determines the prediction.
example {σ : Type} {live asset peers keys owner book s}
    (a : World.Address) (n : Nat) (valid : DSL.CurveLP.Valid s)
    (word : n < 2^256) (short : DSL.LP.balance s a.val < n) :
    (roles live asset peers keys).Predict (σ := σ) owner (.denied []) book s
      (.call ⟨asset.val,Assets.redeem,[a.val,n]⟩ (fun _ => .fail)) [Assets.redeem] := by
  refine .leafBlocked rfl (by change Assets.redeem ∈ lpMethods; decide +kernel) ?_
  intro ans h x ok
  have denied := (DSL.CurveLP.burnFrom_iff (static := false) valid owner.isLt a.isLt word).mp h
  rw [DSL.CurveLP.burnResult, ite_eq_left (Or.inr (Or.inr short))] at denied
  have result := congrArg (fun p : Leaf.Result => p.1.result) denied
  rw [result] at ok
  contradiction

-- The certified prices are derived from the current source, including
-- the reassembled layout and branch heights. No budget literals here.
def rows := [depositChecked.map (·.val),removeChecked.map (·.val),
  imbalanceChecked.map (·.val),singleChecked.map (·.val)]
#eval rows
example : rows.all (fun r => match r with
  | some [b] => b.body > 0 && b.frame > b.body
  | _ => false) = true := by native_decide

-- No theorem can derive a frame price from a missing segment cost.
example : ReadGas.Shares.peer.cost (.mload .done) = none := by decide +kernel
example : ReadGas.Shares.peer.cost .revert = none := by decide +kernel
example : Calls.MoveTree.priceBy ReadGas.Shares.peer.reader ReadGas.Shares.peer.writer
    (Calls.MoveTree.levels depositBody - 1) depositBody = none := by native_decide

-- Offsets and selectors come from the current catalog. Corrupt the actual
-- body after its lock acquisition, leaving the selector and gate untouched.
def mutation : Bool := Id.run do
  let [d] := pick methods removeRows | return false
  let [tag] := pick tags removeRows | return false
  let some m := plan.methods.find? (·.tag == tag) | return false
  let altered := code.set (Bucket.body m.pc d.header.size + 4) 0xfe
  let validate (c : Bytes) := Remote.Sequence.check c plan (jumpdests c) tag d.header.size removeBody
  return validate code && !validate altered

example : mutation = true := by native_decide

-- The byte for an indexed MLOAD cannot prove its index range. A bad
-- bound may have a numerical cost but must fail the semantic obligation.
example : Remote.Sequence.Trace.check [81,95,95,93,0] [] (.boundedLoad 1 .done) 0 = true :=
  by decide +kernel
example {σ : Type} (data i e time logs) (Q : Remote.Postcondition σ) (t ws prog) :
    ¬ Remote.Sequence.Trace.eval data i e time logs Q (.boundedLoad 1 .done) [64] t ws prog := by
  simp [Remote.Sequence.Trace.eval]

#print axioms depositChecked
#print axioms removeChecked
#print axioms imbalanceChecked
#print axioms singleChecked
#print axioms Calls.MoveEstimate.mixedRuns
end TestLiquidityGas
