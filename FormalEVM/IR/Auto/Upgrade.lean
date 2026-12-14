import FormalEVM.IR.Auto.Property

namespace FormalEVM.IR.Auto
open EVM Proof.Inventory.Boot

/-- Unallocated words remain available for subsequent implementations.
The address is fresh. Proxy bookkeeping slots need a disjoint projection. -/
def Vacant (l : Layout) (s : Storage.State) := ∀ k, k ∉ occupied l → s.current k = 0
def Ready (d : DSL.Contract) (l : Layout) (s : Storage.State) := Good d l s ∧ Vacant l s

variable {d d' : DSL.Contract} {l l' : Layout} {s t : Storage.State} {raw : List Nat}
  {init rt : Bytes} {xs : Assignments}

private theorem emptyAfter (keys : ∀ p ∈ xs, slot l p.1 ∈ occupied l)
    (zero : Vacant l s) : Vacant l (applyAll (slot l) xs s) := by
  induction xs generalizing s with
  | nil => exact zero
  | cons x xs ih =>
    obtain ⟨name,amount⟩ := x
    have tail := fun p h => keys p (List.mem_cons_of_mem (name,amount) h)
    rw [applyAll]
    split
    · exact ih tail zero
    apply ih tail
    intro k unused
    have neq : k ≠ slot l name := fun h => unused (h.symm ▸ keys (name,amount) (by simp))
    simp [Storage.State.store,neq,zero k unused]

theorem Verified.fresh (v : Verified raw d l xs init rt) {sender addr value gas access c paid}
    (caller : sender < 2^160)
    (h : Deployment.run init sender addr value gas access = .created c s paid) :
    c = rt ∧ Ready d l s := by
  obtain ⟨_,eq,_,good,_⟩ := v.installed caller h
  refine ⟨eq,good,?_⟩
  rw [v.creation] at h
  dsimp only [Flexible.receipt,Deployment.install,Deployment.reject] at h
  split at h
  · split at h
    · contradiction
    split at h
    · contradiction
    cases h
    exact emptyAfter v.inBounds (fun _ _ => rfl)
  · split at h <;> first | contradiction | split at h <;> contradiction

/-- Every call, including failed dispatch and out of gas, preserves the
physical reserve. This is stronger than a fact about decoded field values. -/
theorem Runtime.ready (v : Runtime d l rt) (i : Input) {e : Storage.Env} (gas : Nat)
    (valid : e.Valid) (ok : Ready d l s) : Ready d l (Storage.run rt i e gas s).2 := by
  rcases v i e s valid ok.1 with bad | ⟨m,_,_,_,r,u,_,_,_,good,run,frame,_⟩
  · rcases outcomes bad.2 gas with h|h <;> rw [h] <;> exact ok
  · rcases settled run gas with h|h
    · rw [h]; exact ok
    · rw [h]
      exact ⟨good,fun k free => (frame k free).trans (ok.2 k free)⟩

/-- Identity on concrete storage. Existing names retain their meaning,
new fields read as zero and no old field may disappear or change its type. -/
def Compatible (d : DSL.Contract) (l : Layout) (d' : DSL.Contract) (l' : Layout) :=
  ((∀ k ∈ d.scalars, k ∈ d'.scalars) ∧ (∀ k ∈ d.addresses, k ∈ d'.addresses)) ∧
  ∀ s, Ready d l s → Ready d' l' s ∧ ∀ k ∈ d'.scalars ++ d'.addresses,
    state l' s (.scalar k) = if k ∈ d.scalars ++ d.addresses then state l s (.scalar k) else 0

/-- Actual storage is threaded through an arbitrary number of calls. The
execution environment supplies the per-transaction original slot values. -/
inductive History (code : Bytes) (start : Storage.State) : Storage.State → Prop where
  | nil : History code start start
  | next {prev : Storage.State} (i : Input) (e : Storage.Env) (gas : Nat) :
      History code start prev → e.Valid → History code start (Storage.run code i e gas prev).2

theorem Runtime.history (v : Runtime d l rt) (ok : Ready d l s)
    (steps : History rt s t) : Ready d l t := by
  induction steps with
  | nil => exact ok
  | next i e gas _ valid ih => exact v.ready i gas valid ih

/-- Replacing code while keeping every physical word, between any two calls.
This judgment does not grant authority to replace code at an address. -/
theorem Compatible.migrate {raw' xs' init' rt' sender addr value gas access c paid u}
    (upgrade : Compatible d l d' l')
    (before : Verified raw d l xs init rt) (after : Verified raw' d' l' xs' init' rt')
    (caller : sender < 2^160)
    (created : Deployment.run init sender addr value gas access = .created c s paid)
    (earlier : History c s t) (later : History rt' t u) :
    Ready d' l' t ∧
    (∀ k ∈ d'.scalars ++ d'.addresses, state l' t (.scalar k) =
      if k ∈ d.scalars ++ d.addresses then state l t (.scalar k) else 0) ∧ Ready d' l' u := by
  obtain ⟨rfl,start⟩ := before.fresh caller created
  obtain ⟨a,b⟩ := upgrade.2 t (before.runtime.history start earlier)
  exact ⟨a,b,after.runtime.history a later⟩

/-- A certificate binds both specifications to both literal code images.
Only storage compatibility is asserted. An upgrade may change the API. -/
def Replacement (a : List Nat) (createA rtA : Bytes)
    (b : List Nat) (createB rtB : Bytes) : Prop :=
  ∃ left fromLayout fromInit right toLayout toInit,
    Verified a left fromLayout fromInit createA rtA ∧
    Verified b right toLayout toInit createB rtB ∧
    Compatible left fromLayout right toLayout

end FormalEVM.IR.Auto
