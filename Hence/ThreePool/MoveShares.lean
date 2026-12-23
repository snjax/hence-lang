import Hence.IR.Auto.Batch.MoveTotal
import Hence.ThreePool.MoveForecast

/-! Lift the accepted headers of the LP profile to the variable-call forecast.
The ABI checks and acknowledgement rule hold at every valid ledger state. -/
namespace Hence.ThreePool.MoveForecast
open IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed.Calls
open Timed.Calls.MoveForecast
open ReadGas.Shares (peer)
open DSL.ThreePool DSL.Fixed

private theorem recognized {q : Request} {op : Tokens.Op} (args : q.method.accepts q.args = true)
    (same : op.request q.target = q) :
    (if op.request q.target = q ∧ q.method.accepts q.args = true then some op else none).isSome = true := by
  simp [same,args]

-- Reduce each header at each possible arity. For a supported request
-- the decoder must reconstruct the original request exactly.
private theorem recognizedAll {q : Request} (called : q.method ∈ peer.headers)
    (args : q.method.accepts q.args = true) : (Tokens.decode q).isSome = true := by
  obtain ⟨t,h,xs⟩ := q
  change h ∈ lpMethods at called
  simp only [lpMethods,List.mem_cons,List.not_mem_nil,or_false] at called
  rcases called with rfl | rfl | rfl <;>
    match xs with
    | [] | [_] | [_,_] | _::_::_::_ =>
      first
      | apply recognized args; rfl
      | repeat' replace args := (Bool.and_eq_true_iff.mp args).2
        contradiction

-- Check every decoder operation against the same resume rule.
private theorem acknowledged (op : Tokens.Op) (s : DSL.State) (caller t n : Nat)
    (ok : (op.result s caller).1.result = .success n) :
    (op.request t).method.view = true ∨ n = 1 := by
  cases op <;> first
    | exact .inl rfl
    | right
      simp only [Tokens.Op.result,DSL.CurveLP.delegatedResult,DSL.CurveLP.mintResult,
        DSL.CurveLP.burnResult,DSL.LP.sendResult,DSL.LP.spendResult,Bool.false_eq_true,ite_false] at ok
      repeat' split at ok
      all_goals first | contradiction | exact (DSL.Result.success.inj ok).symm

theorem shares_available {mix : Mixed peer} {dom : Domain mix} {owner : World.Address} {q : Request}
    (addr : q.target = mix.asset.val) (called : q.method ∈ peer.headers)
    (accepted : q.method.accepts q.args = true) :
    Available dom true owner shares q := by
  refine .leaf accepted addr rfl called ?_
  intro s v
  have recognized := recognizedAll called accepted
  unfold shares
  dsimp only
  split
  next miss =>
    rw [miss] at recognized
    contradiction
  next op decoded =>
    refine ⟨_,rfl,fun n ok => ?_⟩
    have h := acknowledged op s owner.val q.target n ok
    rwa [(Tokens.decoded decoded).1] at h

end Hence.ThreePool.MoveForecast
