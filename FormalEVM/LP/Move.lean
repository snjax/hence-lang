import FormalEVM.LP.Meaning

namespace FormalEVM.LP
open EVM IR
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

variable {live : Scope} {i : Input} {e : Storage.Env} {st : Storage.State} {s : DSL.State}
  {a b n f : Nat}

/-- The recipient is read after the first store, including when a = b.
    The second store is word-exact by conservation of total issuance. -/
private theorem credit (p : Reached code i e st 24400
      ⟨422,[n,a,b,f],[]⟩ (debited st e a n))
    (rep : Represents live st s) (v : DSL.LP.Valid s) (ha : a < 2^160) (hb : b < 2^160)
    (funded : n ≤ DSL.LP.balance s a) (rw : e.static = false) :
    Reached code i e st 49000 ⟨if f = 0 then 437 else 488,[a,b,n],[]⟩ (moved st e a b n) := by
  let t := debited st e a n
  have key := Paths.getCurrent i e t n a b f
  rw [unitKey hb] at key
  have read := (p.fixed key).load rfl (by simp)
  have add := Paths.increase i e (t.touch (units b)) (t.current (units b)) (units b) n a b f
  have fits : n + t.current (units b) < modulus := creditFits rep v ha hb funded e
  rw [Nat.mod_eq_of_lt fits] at add
  have put := (read.fixed add).store rfl rw (by simp)
  exact (put.fixed (Paths.delegated i e (moved st e a b n) n a b f)).relax (by decide)

/-- One proof covers both transfer entries, all amounts, and both outcomes
    of the balance check. An unfunded static call reverts before SSTORE. -/
theorem move (p : Reached code i e st 136 ⟨404,[n,a,b,f],[]⟩ st)
    (rep : Represents live st s) (v : DSL.LP.Valid s) (ha : a < 2^160) (hb : b < 2^160) :
    if n > DSL.LP.balance s a then Finished code i e st reserve true [] st
    else if e.static then ∀ gas, Storage.run code i e gas st = (.exception,st)
    else Reached code i e st 49000 ⟨if f = 0 then 437 else 488,[a,b,n],[]⟩ (moved st e a b n) := by
  have key := Paths.getFunds i e st n a b f
  rw [unitKey ha] at key
  have read := (p.fixed key).load rfl (by simp)
  let t := st.touch (units a)
  let x := st.current (units a)
  have eq : x = DSL.LP.balance s a := rep.funds a ha
  have path := read.fixed (Paths.enough i e t x (units a) n a b f)
  split
  next short =>
    rw [ite_eq_left (show x < n by rw [eq]; exact short)] at path
    exact path.abort rejectValid (by simp) (by decide)
  next enough =>
    rw [ite_eq_right (show ¬ x < n by rw [eq]; exact enough)] at path
    have funded := Nat.le_of_not_gt enough
    have debit := Paths.subtract i e t x (units a) n a b f
    rw [subWord (show x < modulus by rw [eq]; exact v.balance a) (by rw [eq]; exact funded)] at debit
    have ready := path.fixed debit
    cases ro : e.static with
    | true => exact ready.staticWrite rfl ro
    | false =>
      have write := ready.store rfl ro (by simp)
      exact credit (write.relax (by decide)) rep v ha hb funded ro

end FormalEVM.LP
