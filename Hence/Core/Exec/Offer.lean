import Hence.Core.Exec.Talk

/-! What the prover shows about a call that leaves methods open.

The specification comes to this call, others see the tables that the code has
written so far, and these fulfil the invariants. What follows the call starts
from the tables that the open methods left behind, see `passed`. -/
namespace Hence.Core.Exec
open EVM Spec

/-- The next thing that the specification does is this call, which names the gas `g`, with tables of which `W` holds. -/
def Offered (P : Package) (a : World.Kind × Nat × Bytes) (g : Option Nat) (ms : List String) (W : State → Prop) (f : Flow) : Prop :=
  ∃ q t k, f = .call q (some ⟨t,ms⟩) k ∧ Carries a g q ∧ Valid P.spec t ∧ W t

section
variable {P : Package} {a : World.Kind × Nat × Bytes} {n : Option Nat} {ms : List String} {W : State → Prop} {t : State}

theorem Offered.ite {q : Prop} [Decidable q] {f g : Flow} (yes : q → Offered P a n ms W f)
    (no : ¬ q → Offered P a n ms W g) : Offered P a n ms W (if q then f else g) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Offered.named {v : Nat} {k : Nat → Flow} (all : ∀ x, x = v → Offered P a n ms W (k x)) :
    Offered P a n ms W (Spec.named v k) := all v rfl

open Classical in
/-- Both sides made the same call before. -/
theorem Offered.agreed {b c : World.Kind × Nat × Bytes} {f g : Flow} (same : b = c)
    (rest : Offered P a n ms W f) : Offered P a n ms W (if Agreed b c then f else g) := by
  rw [ite_eq_left (show Agreed b c from same)]; exact rest

theorem Offered.opened {s : State} {us : List Update} {to v : Nat} {name : String} {ins outs : List Slot}
    {view pay wide : Bool} {args : List Nat} {trust : Trust} {k : State → Reply → Flow}
    (state : commit P.spec false s us = .ok t) (valid : Valid P.spec s)
    (same : a = (if view then .staticCall else .call v,to,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) (is : W t) :
    Offered P a none ms W (Spec.opened ms (.call to v ⟨name,ins,outs,view,pay,wide⟩ args trust) k (commit P.spec false s us)) :=
  ⟨.call to v ⟨name,ins,outs,view,pay,wide⟩ args trust,t,k,by rw [state]; rfl,⟨rfl,congrArg some same.symm⟩,
    commit_valid state (.inr valid),is⟩

/-- The same for a payment, which has no calldata. -/
theorem Offered.opened_send {s : State} {us : List Update} {to v : Nat} {k : State → Reply → Flow}
    (state : commit P.spec false s us = .ok t) (valid : Valid P.spec s) (same : a = (.call v,to,[])) (is : W t) :
    Offered P a none ms W (Spec.opened ms (.send to v none) k (commit P.spec false s us)) :=
  ⟨.send to v none,t,k,by rw [state]; rfl,⟨rfl,congrArg some same.symm⟩,commit_valid state (.inr valid),is⟩

/-- A payment that may name `most` gas, and a CALL that named `c`. -/
theorem Offered.opened_capped {s : State} {us : List Update} {to v c most : Nat} {k : State → Reply → Flow}
    (state : commit P.spec false s us = .ok t) (valid : Valid P.spec s) (same : a = (.call v,to,[])) (is : W t) (le : c ≤ most) :
    Offered P a (some c) ms W (Spec.opened ms (.send to v (some most)) k (commit P.spec false s us)) :=
  ⟨.send to v (some most),t,k,by rw [state]; rfl,⟨same,c,rfl,le⟩,commit_valid state (.inr valid),is⟩
end

section
variable [H : Hash] {P : Package} {m : Method} {l : Leaf} {rows : List Row} {σ : Val} {s : State} {low : Nat}

/-! The tables that the specification ends with are those that the code wrote, and the ether covers them. A source that
says nothing about its ether owes only the first. -/

theorem free_into {P : Package} {n : Nat} {W : State → Prop} (owes : P.spec.owes = none) (t : State) (h : W t) :
    W t ∧ P.spec.Backs t n := ⟨h,.free owes _ _⟩

theorem free_founds {P : Package} {n : Nat} {W : State → State → Prop} (owes : P.spec.owes = none) (s t : State) (h : W s t) :
    W s t ∧ P.spec.Backs t n := ⟨h,.free owes _ _⟩

/-- `m` is the ether in normal form. -/
theorem owed_into {P : Package} {n m : Nat} {W : State → Prop} (same : n = m) (t : State) (h : W t ∧ P.spec.Backs t m) :
    W t ∧ P.spec.Backs t n := same ▸ h

theorem owed_founds {P : Package} {n m : Nat} {W : State → State → Prop} (same : n = m) (s t : State)
    (h : W s t ∧ P.spec.Backs t m) : W s t ∧ P.spec.Backs t n := same ▸ h

/-- Whether a call left methods open is known for each call. -/
theorem shut_only (a b : Prop) [Decidable (([] : List String) = [])] : (if ([] : List String) = [] then a else b) = a := ite_eq_left rfl
theorem open_only (m : String) (ms : List String) (a b : Prop) [Decidable (m :: ms = [])] :
    (if m :: ms = [] then a else b) = b := ite_eq_right nofun

theorem unspent_zero (b : Nat) : unspent b 0 = b := by unfold unspent; split <;> omega

/-- While a payment is under way, others can see the contract with it or, if the EVM refuses it, without. -/
theorem backs_unspent {p : Core.Spec} {t : State} {b v : Nat} (paid : v ≤ b → p.Backs t (b - v)) (refused : b < v → p.Backs t b) :
    p.Backs t (unspent b v) := by
  unfold unspent; split
  · exact paid ‹_›
  · exact refused (Nat.lt_of_not_le ‹_›)

omit H in
theorem Leaf.Spends.known {P : Package} [Hash] {l : Leaf} {σ : Val} {o : Spec.Owed} (h : l.Spends P σ) (owes : P.spec.owes = some o) :
    Spent P σ l.past := h (by rw [owes]; nofun)

theorem offers_open {x : Sent} {xs : List Sent} {a : World.Kind × Nat × Bytes} {ms : List String} {u : State} {W : State → Prop}
    {os cs : List Heard} (sent : l.state.sent = x :: xs) (is : x.asks σ = a) (gas : x.gas = n) (open_ : x.during = ms)
    (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs) (tables : l.tables σ s = u)
    (rs : ∀ t, W t → Wrote P σ rows u t ∧ P.spec.Backs t (unspent (σ.balance (newest xs)) (x.value.den σ))) (long : ¬ lacks m low σ)
    (agree : passed P.spec (fun f => Offered P a n ms W (play nothing .stuck cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Offers P m low rows σ s := by
  subst is gas open_ old hs tables
  unfold Leaf.Offers
  rw [sent]
  refine ⟨long,fun g to stays => ?_⟩
  obtain ⟨q,t,k,follows,sends,valid,state⟩ := passed_sound agree g to stays
  exact ⟨q,t,k,play_asks follows,sends,valid,rs t state⟩
end

end Hence.Core.Exec
