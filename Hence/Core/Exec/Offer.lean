import Hence.Core.Exec.Talk

/-! What the prover shows about a call that leaves methods open.

The specification comes to this call, others see the tables that the code has
written so far, and these fulfil the invariants. What follows the call starts
from the tables that the open methods left behind, see `passed`. -/
namespace Hence.Core.Exec
open EVM Spec

/-- The next thing that the specification does is this call. -/
def Offered (P : Package) (a : World.Kind × Nat × Bytes) (ms : List String) (t : State) (f : Flow) : Prop :=
  ∃ q k, f = .call q (some ⟨t,ms⟩) k ∧ Abi.sent q = some a ∧ Valid P.spec t

section
variable {P : Package} {a : World.Kind × Nat × Bytes} {ms : List String} {t : State}

theorem Offered.ite {q : Prop} [Decidable q] {f g : Flow} (yes : q → Offered P a ms t f)
    (no : ¬ q → Offered P a ms t g) : Offered P a ms t (if q then f else g) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem Offered.named {v : Nat} {k : Nat → Flow} (all : ∀ x, x = v → Offered P a ms t (k x)) :
    Offered P a ms t (Spec.named v k) := all v rfl

open Classical in
/-- Both sides made the same call before. -/
theorem Offered.agreed {b c : World.Kind × Nat × Bytes} {f g : Flow} (same : b = c)
    (rest : Offered P a ms t f) : Offered P a ms t (if Agreed b c then f else g) := by
  rw [ite_eq_left (show Agreed b c from same)]; exact rest

theorem Offered.opened {s : State} {us : List Update} {to v : Nat} {name : String} {ins outs : List Slot}
    {view pay : Bool} {args : List Nat} {trust : Trust} {k : State → Reply → Flow}
    (state : commit P.spec false s us = .ok t) (valid : Valid P.spec s)
    (same : a = (if view then .staticCall else .call v,to,
      EVM.write 4 (EVM.methodID (Spec.canonical name ins)) ++ Abi.encode ins args)) :
    Offered P a ms t (Spec.opened ms (.call to v ⟨name,ins,outs,view,pay⟩ args trust) k (commit P.spec false s us)) :=
  ⟨.call to v ⟨name,ins,outs,view,pay⟩ args trust,k,by rw [state]; rfl,congrArg some same.symm,
    commit_valid state (.inr valid)⟩
end

section
variable [H : Hash] {P : Package} {m : Method} {l : Leaf} {rows : List Row} {σ : Val} {s : State} {low : Nat}

theorem offers_open {x : Sent} {xs : List Sent} {a : World.Kind × Nat × Bytes} {ms : List String} {u t : State}
    {os cs : List Heard} (sent : l.state.sent = x :: xs) (is : x.asks σ = a) (open_ : x.during = ms)
    (old : l.before.map (·.heard σ) = os) (hs : l.since.map (·.heard σ) = cs) (tables : l.tables σ s = u)
    (rs : post σ rows u = t) (long : ¬ tooShort low σ)
    (agree : passed (fun f => Offered P a ms t (play nothing .stuck cs f)) os
      (m.flow P.spec false s (ctx σ.base σ.frame) (called m σ))) :
    l.Offers P m low rows σ s := by
  subst is open_ old hs tables rs
  unfold Leaf.Offers
  rw [sent]
  refine ⟨long,fun g to => ?_⟩
  obtain ⟨q,k,follows,sends,valid⟩ := passed_sound agree g to
  exact ⟨q,k,play_asks follows,sends,valid⟩
end

end Hence.Core.Exec
