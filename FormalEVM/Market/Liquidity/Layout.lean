import FormalEVM.Market.Liquidity.Admission
import FormalEVM.DSL.Exchange.Liquidity.Ledger

namespace FormalEVM.Market.Liquidity
open EVM Storage
open DSL.LP (supply balance mint burn)
open LP (units)
set_option maxHeartbeats 300000

def issued (st : State) (e : Env) (shares : Nat) := st.store e 1 shares

def fresh (st : State) (e : Env) (amount : Nat) : State :=
  (issued st e amount).store e (units e.caller) amount

def credit (st : State) (e : Env) (shares balance : Nat) : State :=
  ((issued st e shares).touch (units e.caller)).store e (units e.caller) balance

def debit (st : State) (e : Env) (shares balance : Nat) : State :=
  (st.store e (units e.caller) balance).store e 1 shares

/-- Exact storage impact, independently of the order of writes. -/
structure Resized (st u : State) (owner quantity total : Nat) : Prop where
  shares : u.current 1 = total
  funds : u.current (units owner) = quantity
  frame : ∀ k, k ≠ 1 → k ≠ units owner → u.current k = st.current k

variable {st u : State} {live : LP.Scope} {s : DSL.State} {e : Env}
    {owner x y n : Nat}

theorem fresh_resize (st : State) (e : Env) (n : Nat) :
    Resized st (fresh st e n) e.caller n n := by
  constructor
  · rw [fresh,State.store_other _ _ (show 1 ≠ units e.caller by unfold units;omega)]
    exact State.store_at ..
  · exact State.store_at ..
  · intro k a b; rw [fresh,issued,State.store_other _ _ b,State.store_other _ _ a]

theorem credit_resize (st : State) (e : Env) (x y : Nat) :
    Resized st (credit st e x y) e.caller y x := by
  constructor
  · rw [credit,State.store_other _ _ (show 1 ≠ units e.caller by unfold units;omega)]
    exact State.store_at st e 1 x
  · exact State.store_at ..
  · intro k a b
    rw [credit,State.store_other _ _ b]
    exact State.store_other st e (v := x) a

theorem debit_resize (st : State) (e : Env) (x y : Nat) :
    Resized st (debit st e x y) e.caller y x := by
  constructor
  · exact State.store_at ..
  · rw [debit,State.store_other _ _ (show units e.caller ≠ 1 by unfold units;omega),State.store_at]
  · intro k a b; rw [debit,State.store_other _ _ a,State.store_other _ _ b]

theorem Resized.preserves {t : DSL.State} (h : Resized st u owner x y)
    (rep : Exchange.Represents live st s) (bound : owner < 2^160)
    (total : supply t = y) (funds : balance t owner = x)
    (other : ∀ a, owner ≠ a → balance t a = balance s a)
    (limits : ∀ a b, DSL.LP.allowance t a b = DSL.LP.allowance s a b)
    (token : DSL.Exchange.token t = DSL.Exchange.token s)
    (factory : DSL.Exchange.factory t = DSL.Exchange.factory s) :
    Exchange.Represents live u t := by
  constructor
  · constructor
    · exact h.shares.trans total.symm
    · intro a ha
      by_cases same : owner = a
      · subst a; exact h.funds.trans funds.symm
      rw [other a same,h.frame _ (by unfold units;omega) (by unfold units;omega),rep.lp.funds _ ha]
    · intro a b ab
      have large := LP.limit_ge a b
      rw [limits,h.frame _ (by omega) (LP.distinct bound a b).symm,rep.lp.limits a b ab]
  · rw [token,h.frame _ (by decide) (by unfold units;omega),rep.token]
  · rw [factory,h.frame _ (by decide) (by unfold units Exchange.factorySlot;omega),rep.factory]

theorem Resized.toMint (h : Resized st u owner (balance s owner + n) (supply s + n))
    (rep : Exchange.Represents live st s) (bound : owner < 2^160) :
    Exchange.Represents live u (mint s owner n) :=
  h.preserves rep bound (by simp) (by simp) (fun a ne => by simp [ne])
    (fun _ _ => by simp) rfl rfl

theorem Resized.toBurn (h : Resized st u owner (balance s owner - n) (supply s - n))
    (rep : Exchange.Represents live st s) (bound : owner < 2^160) :
    Exchange.Represents live u (burn s owner n) :=
  h.preserves rep bound (by simp) (by simp) (fun a ne => by simp [ne])
    (fun _ _ => by simp) rfl rfl

theorem fresh_rep (rep : Exchange.Represents live st s) (valid : DSL.Exchange.Valid s)
    (bound : e.caller < 2^160) (empty : supply s = 0) (amount : Nat) :
    Exchange.Represents live (fresh st e amount) (mint s e.caller amount) := by
  have zero : balance s e.caller = 0 :=
    Nat.eq_zero_of_le_zero (empty ▸ valid.lp.issued.bound e.caller)
  apply Resized.toMint _ rep bound
  rw [zero,empty,Nat.zero_add]
  exact fresh_resize st e amount

theorem credit_rep (rep : Exchange.Represents live st s) (bound : e.caller < 2^160) (amount : Nat) :
    Exchange.Represents live (credit st e (supply s+amount) (balance s e.caller+amount))
      (mint s e.caller amount) :=
  (credit_resize ..).toMint rep bound

theorem debit_rep (rep : Exchange.Represents live st s) (bound : e.caller < 2^160) (amount : Nat) :
    Exchange.Represents live (debit st e (supply s-amount) (balance s e.caller-amount))
      (burn s e.caller amount) :=
  (debit_resize ..).toBurn rep bound

end FormalEVM.Market.Liquidity
