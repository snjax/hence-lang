import FormalEVM.Proof.Inventory.Derived.Core
import FormalEVM.Proof.Inventory.Boot

/- Filtering the initializers is justified only for physical slots.
   The original total and all initial values still come from d. -/
namespace FormalEVM.Proof.Inventory.Derived
open EVM DSL.Inventory

variable {d : Scheme} {cfg : Config}

private theorem declared (ok : d.Valid) :
    ∀ p ∈ (physical d cfg).initial, p.1 ∈ (physical d cfg).slots := by
  intro p h
  obtain ⟨mem,other⟩ := List.mem_filter.mp h
  exact (stored ok).mpr ⟨by simpa using other,ok.declared _ mem⟩

theorem fresh (ok : d.Valid) (l : Valid d cfg) (addr : Nat) (access : Deployment.AccessList) :
    Boot.Fresh cfg.slot (physical d cfg).initial (Deployment.initial addr access) := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  have h : ((physical d cfg).initial.map Prod.fst).Nodup :=
    (List.filter_sublist.map Prod.fst).nodup ok.initKeys
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
  exact h.imp_of_mem fun ha hb ne eq =>
    ne (l.2.separate _ (declared ok _ ha) _ (declared ok _ hb) eq)

private theorem kept {x hidden : String} (hx : x ≠ hidden) (xs : Boot.Assignments) :
    get (initialState (xs.filter fun p => p.1 != hidden)) x = get (initialState xs) x := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y,v⟩ := p
    by_cases eq : y = hidden
    · subst y
      simpa [DSL.Inventory.get,initialState,hx] using ih
    by_cases same : x = y
    · simp [DSL.Inventory.get,initialState,eq,same]
    · simpa [DSL.Inventory.get,initialState,eq,same] using ih

theorem models (ok : d.Valid) (l : Valid d cfg) (addr : Nat) (access : Deployment.AccessList) :
    (rep d cfg).models (Boot.post (physical d cfg) cfg.slot addr access) (init d) := by
  have atSlot : ∀ x ∈ (physical d cfg).slots,
      (Boot.post (physical d cfg) cfg.slot addr access).current (cfg.slot x) = get (init d) x :=
    fun x hx => (Boot.at_slot l.2 hx (declared ok) (fresh ok l addr access) rfl).trans
      (kept ((stored ok).mp hx).1 d.initial)
  refine ⟨?_,initial_good d,atSlot⟩
  intro k _
  by_cases linked : ∃ x ∈ (physical d cfg).slots, k = cfg.slot x
  · obtain ⟨x,hx,rfl⟩ := linked
    rw [atSlot x hx]
    exact (initial_good d).fits ok ((stored ok).mp hx).2
  · have clear : (Boot.post (physical d cfg) cfg.slot addr access).current k = 0 :=
      Boot.untouched (xs := (physical d cfg).initial) (s := Deployment.initial addr access)
        (fun p hp e => linked ⟨_,declared ok _ hp,e⟩)
    rw [clear]
    decide

end FormalEVM.Proof.Inventory.Derived
