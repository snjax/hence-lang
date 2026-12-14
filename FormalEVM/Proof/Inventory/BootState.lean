import FormalEVM.Proof.Inventory.Layout
import FormalEVM.EVM.Deployment

/- Constructor state is calculated over the actual warm keys and initializers.
   The layout proof rules out both overwriting an earlier slot and claiming
   warm or discounted SSTORE prices through duplicate initialization. -/
namespace FormalEVM.Proof.Inventory.Boot
open EVM DSL.Inventory

abbrev Assignments := List (String × Nat)

def applyAll (slot : String → Nat) : Assignments → Storage.State → Storage.State
  | [], s => s
  | (x,v)::xs, s =>
    if v = 0 then applyAll slot xs s else applyAll slot xs (s.store {} (slot x) v)

def post (d : Scheme) (slot : String → Nat) (addr : Nat) (access : Deployment.AccessList) :=
  applyAll slot d.initial (Deployment.initial addr access)

variable {slot : String → Nat} {d : Scheme} {xs : Assignments}
  {x : String} {v : Nat} {s : Storage.State}

structure Fresh (slot : String → Nat) (xs : Assignments) (s : Storage.State) : Prop where
  distinct : (xs.map (fun p => slot p.1)).Nodup
  clear : ∀ p ∈ xs, s.current (slot p.1) = 0

theorem Fresh.start (ok : d.Valid) (l : Layout d slot) (addr : Nat) (access : Deployment.AccessList) :
    Fresh slot d.initial (Deployment.initial addr access) := by
  refine ⟨?_, fun _ _ => rfl⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  have h := ok.initKeys
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h
  exact h.imp_of_mem fun ha hb ne eq => ne (l.separate _ (ok.declared _ ha) _ (ok.declared _ hb) eq)

theorem Fresh.other (h : Fresh slot ((x,v)::xs) s) : ∀ p ∈ xs, slot x ≠ slot p.1 := by
  intro p hp eq
  exact (List.nodup_cons.mp h.distinct).1 (List.mem_map.mpr ⟨p,hp,eq.symm⟩)

theorem Fresh.tail (h : Fresh slot ((x,v)::xs) s) : Fresh slot xs s :=
  ⟨(List.nodup_cons.mp h.distinct).2,fun p hp => h.clear p (List.mem_cons_of_mem _ hp)⟩

theorem Fresh.stored (h : Fresh slot ((x,v)::xs) s) :
    Fresh slot xs (s.store {} (slot x) v) := by
  refine ⟨h.tail.distinct,fun p hp => ?_⟩
  rw [Storage.State.store_other _ _ (h.other p hp).symm]
  exact h.tail.clear _ hp

theorem untouched {k : Nat} (h : ∀ p ∈ xs, k ≠ slot p.1) :
    (applyAll slot xs s).current k = s.current k := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,v⟩ := p
    rw [List.forall_mem_cons] at h
    rw [applyAll]
    split
    · exact ih h.2
    · rw [ih h.2, Storage.State.store_other _ _ h.1]

theorem refund (h : Fresh slot xs s) : (applyAll slot xs s).refund = s.refund := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,v⟩ := p
    rw [applyAll]
    split
    · exact ih h.tail
    · next nz =>
      have z : s.current (slot x) = 0 := h.clear (x,v) (by simp)
      rw [ih h.stored]
      simp [Storage.State.store,Storage.refundDelta,z,nz]

private theorem at_slot (l : Layout d slot) (hx : x ∈ d.slots)
    (inScope : ∀ p ∈ xs, p.1 ∈ d.slots) (h : Fresh slot xs s)
    (z : s.current (slot x) = 0) : (applyAll slot xs s).current (slot x) = get (initialState xs) x := by
  induction xs generalizing s with
  | nil => exact z
  | cons p ps ih =>
    obtain ⟨y,v⟩ := p
    rw [List.forall_mem_cons] at inScope
    rw [applyAll]
    by_cases eq : x = y
    · subst y
      split
      · next zero => simp [untouched h.other,z,DSL.Inventory.get,initialState,zero]
      · simp [untouched h.other,DSL.Inventory.get,initialState]
    · have ne : slot x ≠ slot y := fun k => eq (l.separate x hx y inScope.1 k)
      have same : get (initialState ((y,v)::ps)) x = get (initialState ps) x := by
        simp [DSL.Inventory.get,initialState,eq]
      rw [same]
      split
      · exact ih inScope.2 h.tail z
      · exact ih inScope.2 h.stored (by rw [Storage.State.store_other _ _ ne, z])

theorem unrelated (ok : d.Valid) (addr : Nat) (access : Deployment.AccessList) {k : Nat}
    (h : ∀ x ∈ d.slots, k ≠ slot x) : (post d slot addr access).current k = 0 :=
  untouched (xs := d.initial) (s := Deployment.initial addr access)
    (fun p hp => h p.1 (ok.declared _ hp))

theorem models (ok : d.Valid) (l : Layout d slot) (addr : Nat) (access : Deployment.AccessList) :
    Models d slot (post d slot addr access) (init d) := by
  have atSlot : ∀ x ∈ d.slots, (post d slot addr access).current (slot x) = get (init d) x :=
    fun x hx => at_slot l hx ok.declared (Fresh.start ok l addr access) rfl
  refine ⟨?_,initial_good d,atSlot⟩
  intro k _
  by_cases linked : ∃ x ∈ d.slots, k = slot x
  · obtain ⟨x,hx,rfl⟩ := linked
    rw [atSlot x hx]
    exact (initial_good d).fits ok hx
  · rw [unrelated ok addr access (fun x hx e => linked ⟨x,hx,e⟩)]
    decide

end FormalEVM.Proof.Inventory.Boot
