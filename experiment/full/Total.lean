import full.Interface
namespace Proof.V1
open AMM AMM.V1
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

-- No .unsupported leaf, including after an arbitrary sequence of replies.
inductive Complete : Result → Prop
  | ok (s ret events) : Complete (.ok s ret events)
  | revert : Complete .revert
  | fault : Complete .fault
  | call (q : Request) (k : Reply → Result) (h : ∀ r, Complete (k r)) :
      Complete (.call q k)

private theorem choose {p : Prop} [Decidable p] {a b : Result}
    (u : Complete a) (v : Complete b) : Complete (if p then a else b) := by
  split <;> assumption

theorem completeEffect (e : Frame) (s : Store) (a : Action) : Complete (effect e s a) := by
  cases a
  case' quote r o => cases o
  case' buy g o => cases g <;> cases o
  all_goals
    simp only [effect,quote,buy,buyExact,sell,routed,route,mint,burn,destination,
      reserves,readonly,deposit,pay,externalCall,sendETH,purchase,contractAt,call,
      move,spend,checkedMul,checkedAdd,write,need,reject,branch,
      Bool.false_eq_true,↓reduceIte]
    repeat' first
      | apply choose
      | apply Complete.ok
      | apply Complete.revert
      | apply Complete.fault
      | (apply Complete.call; intro r)

theorem noHoles (e : Frame) (s m : Store) : Complete (IR.V1.invoke e s m) := by
  rw [allInputs]
  unfold reaction
  split
  · simp only [buy,reserves,pay,externalCall,purchase,contractAt,call,write,need,reject,
      branch,↓reduceIte]
    repeat' first
      | apply choose
      | apply Complete.ok
      | apply Complete.revert
      | apply Complete.fault
      | (apply Complete.call; intro r)
  · split
    · apply completeEffect
    · exact .revert
end Proof.V1
