import FormalEVM.Proof.Inventory.Handler
import FormalEVM.Proof.Inventory.Complement.Core

/- A proposal selects one field to reconstruct and a layout for all the
   remaining fields. Only physical slots participate in the frame condition. -/
namespace FormalEVM.Proof.Inventory.Derived
open EVM DSL.Inventory

structure Config where
  hidden : String
  slot : String → Nat

def physical (d : Scheme) (cfg : Config) : Scheme :=
  {d with slots := d.slots.erase cfg.hidden, initial := d.initial.filter (fun p => p.1 != cfg.hidden)}

def Valid (d : Scheme) (cfg : Config) :=
  cfg.hidden ∈ d.slots ∧ Layout (physical d cfg) cfg.slot

instance (d : Scheme) (cfg : Config) : Decidable (Valid d cfg) := by unfold Valid; infer_instance

def rep (d : Scheme) (cfg : Config) := relative d (physical d cfg) cfg.slot

def keys (d : Scheme) (cfg : Config) : List Nat :=
  (physical d cfg).slots.map cfg.slot

def rest (d : Scheme) (cfg : Config) (first : String) : List Nat :=
  ((physical d cfg).slots.erase first).map cfg.slot

def sum (s : Storage.State) (ks : List Nat) := (ks.map s.current).sum

variable {d : Scheme} {cfg : Config} {s : Storage.State} {st : DSL.State} {x y : String}

theorem stored (ok : d.Valid) :
    x ∈ (physical d cfg).slots ↔ x ≠ cfg.hidden ∧ x ∈ d.slots :=
  ok.distinct.mem_erase_iff

private theorem sumPerm {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

theorem conservation (valid : Valid d cfg) (model : (rep d cfg).models s st) :
    get st cfg.hidden + sum s (keys d cfg) = d.total := by
  have same : ((physical d cfg).slots.map cfg.slot).map s.current =
      (physical d cfg).slots.map (get st) := by
    rw [List.map_map]
    exact List.map_congr_left model.2.2
  rw [sum,keys,same]
  exact (sumPerm ((List.perm_cons_erase valid.1).map (get st))).symm.trans model.2.1

theorem determine (valid : Valid d cfg) (ok : d.Valid) {u : DSL.State}
    (a : (rep d cfg).models s st) (b : (rep d cfg).models s u) (hx : x ∈ d.slots) :
    get st x = get u x := by
  by_cases hidden : x = cfg.hidden
  · subst x
    exact Nat.add_right_cancel ((conservation valid a).trans (conservation valid b).symm)
  have key := (stored (cfg := cfg) ok).mpr ⟨hidden,hx⟩
  exact (a.2.2 _ key).symm.trans (b.2.2 _ key)

theorem reordered (hx : x ∈ (physical d cfg).slots) :
    s.current (cfg.slot x) + sum s (rest d cfg x) = sum s (keys d cfg) :=
  (sumPerm (((List.perm_cons_erase hx).map cfg.slot).map s.current)).symm

def touched : List Nat → Storage.State → Storage.State
  | [], s => s
  | k::ks, s => touched ks (s.touch k)

@[simp] theorem current_touched (ks : List Nat) (s : Storage.State) :
    (touched ks s).current = s.current := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (s.touch k)

@[simp] theorem logs_touched (ks : List Nat) (s : Storage.State) :
    (touched ks s).logs = s.logs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (s.touch k)

theorem unchanged (model : (rep d cfg).models s st) (ks : List Nat) :
    (rep d cfg).models (touched ks s) st ∧ (rep d cfg).keeps s (touched ks s) := by
  refine ⟨⟨?_,model.2.1,?_⟩,logs_touched _ _,?_⟩
  · unfold Storage.State.Valid
    rw [current_touched]
    exact model.1
  · rw [current_touched]
    exact model.2.2
  · rw [current_touched]
    exact fun _ _ => rfl

end FormalEVM.Proof.Inventory.Derived
