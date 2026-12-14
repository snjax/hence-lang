import FormalEVM.Token.From
import FormalEVM.Token.Execute

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (bal limit spend unlimited fromPlan fromNext sendPlan)
set_option maxRecDepth 16000
set_option maxHeartbeats 350000
attribute [local irreducible] arg Move.Expected Move.Paid

variable {i : Input} {keys : Scope} {s : DSL.State} {st : Storage.State} {e : Storage.Env}

theorem Receipt.ofBill {reason : DSL.Failure} {data : Bytes} {cost : Nat}
    (run : ∀ gas, Storage.run code i e gas st = ((Bill.mk cost true data).settle gas,st))
    (wire : ErrorData reason data) :
    Receipt keys .bool i e st s ⟨.failure reason,[]⟩ s := by
  refine .revert wire (Nat.le_refl cost) ?_
  intro gas
  rw [run,Bill.settle]
  split <;> rfl

private theorem afterSpend {src dst n : Nat}
    (allowed : n ≤ s (limit src e.caller)) (owner : src ≠ 0) (caller : e.caller ≠ 0)
    (writable : n = 0 ∨ s (limit src e.caller) = unlimited ∨ e.static = false)
    (p : Move.Expected keys i e st s (spend s src e.caller n) src dst n) :
    Receipt keys .bool i e st s (fromPlan s src dst e.caller n e.static).toOutcome
      (fromNext s src dst e.caller n e.static) := by
  have plan : (fromPlan s src dst e.caller n e.static).toOutcome =
      (sendPlan s src dst n e.static).toOutcome := by
    unfold fromPlan
    dsimp only
    rw [ite_eq_right (fun no => no allowed),ite_eq_right owner,ite_eq_right caller]
    split
    · rfl
    next h =>
      have ro : e.static = false := by grind
      rw [ro]
      rfl
  have funds : spend s src e.caller n (bal src) = s (bal src) := by
    by_cases skip : n = 0 ∨ s (limit src e.caller) = unlimited
    · simp [spend,skip]
    · unfold spend
      rw [ite_eq_right skip]
      simp [DSL.replace,bal,limit]
  rw [plan]
  unfold Move.Expected at p
  rw [funds] at p
  by_cases zero : dst = 0
  · simpa [sendPlan,fromNext,zero,owner] using p
  by_cases low : s (bal src) < n
  · have lack := Nat.not_le.mpr low
    simpa [sendPlan,fromNext,owner,caller,zero,low,lack] using p
  have enough := Nat.le_of_not_lt low
  cases ro : e.static <;>
    simpa [sendPlan,fromNext,Move.Paid,owner,caller,zero,low,enough,allowed,ro] using p

theorem transferFromReceipt (ok : Decodes .transferFrom i)
    (valid : DSL.Examples.Token.Reachable s)
    (rep : Represents keys st s) (layout : Move.Layout keys (arg i 4) (arg i 36))
    (reads : keys (.allowance (arg i 4) e.caller))
    (sep : Apart keys (.allowance (arg i 4) e.caller)) :
    Receipt keys .bool i e st s
      (fromPlan s (arg i 4) (arg i 36) e.caller (arg i 68) e.static).toOutcome
      (fromNext s (arg i 4) (arg i 36) e.caller (arg i 68) e.static) := by
  have debits : Writable i e (balanceSlot (arg i 4)) := .inr (.inr ⟨ok,.inl rfl⟩)
  have credits : Writable i e (balanceSlot (arg i 36)) := .inr (.inr ⟨ok,.inr (.inl rfl)⟩)
  have grants : Writable i e (allowanceSlot (arg i 4) e.caller) := .inr (.inr ⟨ok,.inr (.inr rfl)⟩)
  have slot := rep _ reads
  simp only [Cell.Matches,Cell.key,Cell.slot] at slot
  by_cases lack : s (limit (arg i 4) e.caller) < arg i 68
  · have h := Nat.not_le.mpr lack
    simp only [fromPlan,fromNext,h,not_false_eq_true,ite_true,false_and,ite_false]
    exact Receipt.ofBill (From.low i e st ok slot lack) (.amount (name := "ERC20InsufficientAllowance") (a := e.caller) (v := s (limit (arg i 4) e.caller)) (n := arg i 68) (by decide +kernel))
  have enough := Nat.le_of_not_lt lack
  by_cases zero : arg i 68 = 0
  · by_cases bad : arg i 4 = 0
    · simp [fromPlan,fromNext,zero,bad]
      exact Receipt.ofBill (From.badOwner i e st ok zero bad) (.address (name := "ERC20InvalidApprover") (a := 0) (by decide +kernel))
    by_cases forbidden : e.caller = 0
    · simp [fromPlan,fromNext,zero,bad,forbidden]
      exact Receipt.ofBill (From.badSpender i e st ok zero bad forbidden) (.address (name := "ERC20InvalidSpender") (a := 0) (by decide +kernel))
    refine afterSpend (e := e) (src := arg i 4) (dst := arg i 36) (n := arg i 68) enough bad forbidden (.inl zero) ?_
    rw [show spend s (arg i 4) e.caller (arg i 68) = s by simp [spend,zero]]
    exact Move.execute (s := s) (mid := s) (src := arg i 4) (dst := arg i 36) (n := arg i 68) (From.zero i e st ok zero bad forbidden) (.inl rfl) rfl rep layout (fun _ _ => rfl) debits credits valid.valid.1
  obtain ⟨owner,caller⟩ := valid.positive_allowance (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero zero) enough)
  by_cases full : s (limit (arg i 4) e.caller) = unlimited
  · refine afterSpend (e := e) (src := arg i 4) (dst := arg i 36) (n := arg i 68) enough owner caller (.inr (.inl full)) ?_
    rw [show spend s (arg i 4) e.caller (arg i 68) = s by simp [spend,full]]
    exact Move.execute (s := s) (mid := s) (src := arg i 4) (dst := arg i 36) (n := arg i 68) (From.infinite i e st ok slot zero full)
      (.inr ⟨e.caller,allowanceRoot (arg i 4),rfl⟩) rfl
      (fun k hk => (rep k hk).touch _) layout (fun _ _ => rfl) debits credits valid.valid.1
  have finite : s (limit (arg i 4) e.caller) < 2^256 - 1 := by
    have bound := (valid.valid.2 (arg i 4) e.caller).1
    unfold unlimited at full
    omega
  by_cases ro : e.static = true
  · simp [fromPlan,fromNext,enough,owner,caller,zero,full,ro]
    exact .readonly ro (From.staticFail i e st ok slot zero enough finite ro)
  have writable := Bool.eq_false_iff.mpr ro
  refine afterSpend (e := e) (src := arg i 4) (dst := arg i 36) (n := arg i 68) enough owner caller (.inr (.inr writable)) ?_
  have path := From.debit i e st ok slot zero enough finite writable
  dsimp only at path
  unfold spend
  dsimp only
  rw [ite_eq_right (fun h => full (h.resolve_left zero))]
  refine Move.execute path (.inr ⟨e.caller,allowanceRoot (arg i 4),rfl⟩) rfl ?_
    layout ?_ debits credits (DSL.Examples.Token.field_unchanged valid.valid.1 _ _ _)
  exact fun k hk => ((rep k hk).touch _).approve e _ (sep k hk)
  exact Preserves.store (st := st.touch (allowanceSlot (arg i 4) e.caller)) (fun _ _ => rfl) grants _

end FormalEVM.Token
