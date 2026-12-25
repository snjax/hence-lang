import Hence.Core.Sound

/-! A malicious compiler could let the constructor send ether away, for example only if the receiver has no code. The new
contract, its logs and all storage would then look as they should. The world after such a creation is refused, because the
statement says where all the ether is. -/
namespace Hence.Core.Sound.Robbed
open World.Calls
open EVM (Bytes Hash)

/-- The world `k`, but the contract `me` has sent `amount` to `x`. -/
def robbed (k : World.Execution.State) (me x : World.Address) (amount : Nat) : World.Execution.State :=
  {k with ledger := k.ledger.transfer me x amount}

theorem moved {j k : World.Execution.State} {payer me x : World.Address} {value amount : Nat} (good : Newborn j k payer me value)
    (some_ : amount ≠ 0) (other : x ≠ me) : ¬ Newborn j (robbed k me x amount) payer me value := fun bad => by
  have same := congrFun (bad.balance.trans good.balance.symm) x
  change (k.ledger.transfer me x amount).balance x = _ at same
  unfold Ledger.transfer at same
  rw [ite_eq_right (not_or.mpr ⟨some_,Ne.symm other⟩)] at same
  dsimp only at same
  rw [ite_eq_right other,ite_eq_left rfl] at same
  omega

variable [Hash] {P : Package} {init : Bytes} {asked : List Bytes} {need amount : Nat} {k : World.Execution.State} {x : World.Address}

/-- In a creation by a transaction. -/
theorem birth {o : Order} (good : P.Begins init asked need o (.created k)) (some_ : amount ≠ 0) (other : x ≠ o.me) :
    ¬ P.Begins init asked need o (.created (robbed k o.me x amount)) := fun bad => by
  cases good with
  | done _ _ _ _ _ here => cases bad with
    | done _ _ _ _ _ there => exact moved here some_ other there

omit [Hash] in
/-- In a creation by one of our contracts. -/
theorem child {v w : Talk} {value : Nat} {a : Nat} (good : v.Leaves value (.returned [a])) (same : w.parent = v.parent)
    (after : w.after = robbed v.after v.fresh x amount) (some_ : amount ≠ 0) (other : x ≠ v.fresh) :
    ¬ w.Leaves value (.returned [a]) := fun bad => by
  have there := bad.2
  rw [show w.fresh = v.fresh by unfold Talk.fresh; rw [same],same,after] at there
  exact moved good.2 some_ other there

end Hence.Core.Sound.Robbed
