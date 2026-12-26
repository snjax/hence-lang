import Hence.Core.Exec.Talk

/-! What the prover shows about a call that leaves methods open.

The specification comes to this call, others see the tables that the code has
written so far, and these fulfil the invariants. What follows the call starts
from the tables that the open methods left behind, see `passed`. -/
namespace Hence.Core.Exec
open EVM Spec

/-- The next thing that the specification does is this call, with tables of which `W` holds. -/
def Offered (P : Package) (a : World.Kind × Nat × Bytes) (ms : List String) (W : State → Prop) (f : Flow) : Prop :=
  ∃ q t k, f = .call q (some ⟨t,ms⟩) k ∧ Abi.sent q = some a ∧ Valid P.spec t ∧ W t

section
variable {P : Package} {a : World.Kind × Nat × Bytes} {ms : List String} {W : State → Prop} {t : State}

theorem Offered.ite {q : Prop} [Decidable q] {f g : Flow} (yes : q → Offered P a ms W f)
    (no : ¬ q → Offered P a ms W g) : Offered P a ms W (if q then f else g) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Offered.named {v : Nat} {k : Nat → Flow} (all : ∀ x, x = v → Offered P a ms W (k x)) :
    Offered P a ms W (Spec.named v k) := all v rfl

open Classical in
/-- Both sides made the same call before. -/
theorem Offered.agreed {b c : World.Kind × Nat × Bytes} {f g : Flow} (same : b = c)
    (rest : Offered P a ms W f) : Offered P a ms W (if Agreed b c then f else g) := by
  rw [ite_eq_left (show Agreed b c from same)]; exact rest

theorem Offered.opened {s : State} {us : List Update} {to v : Nat} {name : String} {ins outs : List Slot}
    {view pay wide : Bool} {args : List Nat} {trust : Trust} {k : State → Reply → Flow}
    (state : commit P.spec false s us = .ok t) (valid : Valid P.spec s)
    (same : a = (if view then .staticCall else .call v,to,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) (is : W t) :
    Offered P a ms W (Spec.opened ms (.call to v ⟨name,ins,outs,view,pay,wide⟩ args trust) k (commit P.spec false s us)) :=
  ⟨.call to v ⟨name,ins,outs,view,pay,wide⟩ args trust,t,k,by rw [state]; rfl,congrArg some same.symm,
    commit_valid state (.inr valid),is⟩
end

section
variable [H : Hash] {P : Package} {m : Method} {l : Leaf} {rows : List Row} {σ : Val} {s : State} {low : Nat}

theorem offers_open {x : Sent} {xs : List Sent} {a : World.Kind × Nat × Bytes} {ms : List String} {u : State} {W : State → Prop}
    {os cs : List Heard} (sent : l.state.sent = x :: xs) (is : x.asks σ = a) (open_ : x.during = ms)
    (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs) (tables : l.tables σ s = u)
    (rs : ∀ t, W t → Wrote P σ rows u t) (long : ¬ lacks m low σ)
    (agree : passed P.spec (fun f => Offered P a ms W (play nothing .stuck cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called P m σ))) :
    l.Offers P m low rows σ s := by
  subst is open_ old hs tables
  unfold Leaf.Offers
  rw [sent]
  refine ⟨long,fun g to stays => ?_⟩
  obtain ⟨q,t,k,follows,sends,valid,state⟩ := passed_sound agree g to stays
  exact ⟨q,t,k,play_asks follows,sends,valid,rs t state⟩
end

end Hence.Core.Exec
