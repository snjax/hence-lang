import FormalEVM.Proof.Inventory.Derived.Write

/- A transfer incident to the omitted coordinate writes exactly the other
   endpoint. All unrelated physical locations remain unchanged. -/
namespace FormalEVM.Proof.Inventory.Derived
open EVM DSL.Inventory
open _root_.FormalEVM.Proof.Inventory.Complement (changed)

inductive Single (d : Scheme) (cfg : Config) (first : String) :
    String → String → List Nat → Bool → Prop where
  | credit : Single d cfg first cfg.hidden first (rest d cfg first) true
  | debit : Single d cfg first first cfg.hidden [] false

variable {d : Scheme} {cfg : Config} {s : Storage.State} {st : DSL.State}
    {first x y : String} {ks : List Nat} {other : Bool} {n : Nat}

theorem Single.simple (dir : Single d cfg first x y ks other) (h : other = false) :
    ks = [] := by cases dir <;> first | rfl | contradiction

theorem funding (valid : Valid d cfg) (m : (rep d cfg).models s st)
    (hf : first ∈ (physical d cfg).slots) (dir : Single d cfg first x y ks other) :
    s.current (cfg.slot first) + sum s ks ≤ d.total ∧
    available s d.total (cfg.slot first) ks other = get st x := by
  have all := conservation valid m
  rw [← reordered hf] at all
  cases dir
  · change _ ∧ d.total - (s.current (cfg.slot first) + sum s (rest d cfg first)) = get st cfg.hidden
    omega
  · exact ⟨by change s.current (cfg.slot first) + 0 ≤ d.total; omega,m.2.2 first hf⟩

theorem preserve (ok : d.Valid) (valid : Valid d cfg) (m : (rep d cfg).models s st)
    (hf : first ∈ (physical d cfg).slots) (dir : Single d cfg first x y ks other)
    (hx : x ∈ d.slots) (hy : y ∈ d.slots) (sep : x ≠ y) (funded : n ≤ get st x)
    (e : Storage.Env) :
    (rep d cfg).models (updated s e (cfg.slot first) ks other n) (DSL.Inventory.put st x y n) ∧
    (rep d cfg).keeps s (updated s e (cfg.slot first) ks other n) := by
  have inv := m.2.1.put ok hx hy sep funded
  have val : changed other (s.current (cfg.slot first)) n = get (DSL.Inventory.put st x y n) first := by
    rw [m.2.2 first hf]
    cases dir
    · rw [get_dst _ sep]; rfl
    · rw [get_src]; rfl
  have fit : changed other (s.current (cfg.slot first)) n < modulus :=
    val.symm ▸ inv.fits ok ((stored ok).mp hf).2
  have same := (unchanged m ((cfg.slot first)::ks)).1
  have away {k : Nat} (ne : k ≠ cfg.slot first) :
      (updated s e (cfg.slot first) ks other n).current k = s.current k := by
    unfold updated
    rw [Storage.State.store_other _ _ ne,current_touched]
    rfl
  refine ⟨⟨Storage.State.Valid.store (s := touched ks (s.touch (cfg.slot first))) same.1 e _ fit,
    inv,?_⟩,logs_touched ks (s.touch (cfg.slot first)),fun k h => away (Ne.symm (h first hf))⟩
  intro z hz
  by_cases eq : z = first
  · subst z
    exact (Storage.State.store_at _ _ _ _).trans val
  have live := ((stored ok).mp hz).1
  rw [away (fun h => eq (valid.2.separate z hz first hf h)),m.2.2 z hz]
  cases dir
  · rw [get_other _ live eq]
  · rw [get_other _ eq live]

end FormalEVM.Proof.Inventory.Derived
