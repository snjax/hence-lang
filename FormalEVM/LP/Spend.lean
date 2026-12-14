import FormalEVM.LP.Write

namespace FormalEVM.LP
open EVM IR
open Token (arg)
set_option maxRecDepth 12000
set_option maxHeartbeats 850000

variable {live : Scope} {i : Input} {e : Storage.Env} {st t : Storage.State} {s : DSL.State}
  {a b n : Nat}

/-- This block runs after both balance writes. Empty REVERT restores the
    original state including logs, warmth, and the refund counter. -/
private theorem deduct (p : Reached code i e st 49000 ⟨488,[a,b,n],[]⟩ t)
    (rw : e.static = false) (fit : t.current (limit a e.caller) < modulus) :
    if n > t.current (limit a e.caller) then Finished code i e st reserve true [] st
    else Finished code i e st reserve false (write 32 1)
      (logged (spent t e a n) e "Transfer" a b n) := by
  let k := limit a e.caller
  let x := t.current k
  let u := t.touch k
  have get : Reached code i e st (49000+85)
      ⟨507,[k,k,a,b,n],write 32 a ++ write 32 e.caller⟩ t :=
    p.fixed (Paths.getCeiling i e t a b n)
  have read := get.load rfl (by simp)
  have check := read.fixed (Paths.permitted i e u x k a b n a e.caller)
  by_cases lack : n > x
  · rw [ite_eq_left lack] at check ⊢
    exact check.abort rejectValid (by simp) (by decide)
  rw [ite_eq_right lack] at check ⊢
  have debit := Paths.decrease i e u x k a b n a e.caller
  have fits : x < modulus := fit
  rw [subWord fits (Nat.le_of_not_gt lack)] at debit
  have store := (check.fixed debit).store rfl rw (by simp)
  let after := spent t e a n
  have q := store.fixed (Paths.deducted i e after a b n a e.caller)
  have pay := q.fixed (Paths.paidFrom i e after a b n a e.caller)
  rw [transferTopic] at pay
  exact pay.logTrue emitValid rw (by decide)

theorem transferFrom (ok : Decodes .transferFrom i) (v : DSL.LP.Valid s)
    (rep : Represents live st s) (sep : Separate live) (pair : live (arg i 4) e.caller) :
    Realizes live e i .transferFrom st s
      (DSL.LP.spendResult s (arg i 4) (arg i 36) e.caller (arg i 68) e.static) := by
  let a := arg i 4
  let b := arg i 36
  let n := arg i 68
  have ha : a < 2^160 := ok.first (by simp)
  have hb : b < 2^160 := ok.second (by simp)
  have start : Reached code i e st 136 ⟨404,[n,a,b,1],[]⟩ st :=
    (beginCall ok e st).fixed (Paths.fromArgs i e st a b)
  change Reached code i e st 136 ⟨404,[arg i 68,a,b,1],[]⟩ st at start
  clear n
  generalize hn : arg i 68 = n at start ⊢
  have exec := move start rep v ha hb
  unfold DSL.LP.spendResult
  by_cases short : n > DSL.LP.balance s a
  · rw [ite_eq_left short] at exec ⊢
    exact .failure exec
  rw [ite_eq_right short] at exec ⊢
  cases ro : e.static with
  | true =>
    rw [ro] at exec
    exact .staticViolation ro exec
  | false =>
    simp only [ro,Bool.false_eq_true,↓reduceIte,Nat.one_ne_zero] at exec
    simp only [Bool.false_eq_true,↓reduceIte]
    let u := moved st e a b n
    have after := rep.move ha hb e n
    have read : u.current (limit a e.caller) = DSL.LP.allowance s a e.caller := by
      exact (after.limits _ _ pair).trans (DSL.LP.allowance_transfer ..)
    have fit : u.current (limit a e.caller) < modulus := read ▸ v.limits _ _
    have run := deduct exec ro fit
    by_cases lack : n > DSL.LP.allowance s a e.caller
    · rw [ite_eq_left lack]
      rw [ite_eq_left (show n > u.current (limit a e.caller) by rw [read]; exact lack)] at run
      exact .failure run
    rw [ite_eq_right lack]
    rw [ite_eq_right (show ¬ n > u.current (limit a e.caller) by rw [read]; exact lack)] at run
    have represented : Represents live (spent u e a n) (DSL.LP.spend s a b e.caller n) := by
      unfold spent
      dsimp only
      rw [read]
      exact ((after.same (u := u.touch (limit a e.caller)) rfl).approve sep pair e _)
    subst n
    exact .success (by decide) (v.spend b e.caller (Nat.le_of_not_gt short))
      (represented.same rfl) (.event (by decide)) run

end FormalEVM.LP
