import FormalEVM.Proof.Inventory.Handler

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory

variable {d : Scheme} {slot : String → Nat} {c : Bytes} {r : Table}

/-- The checker does not prescribe method order, code position, data placement
    or the contents of unreachable regions. -/
def body (slot : String → Nat) (c : Bytes) (pc fail : Nat) (m : Entry) :=
  match m.op with
  | .read x => viewCode c pc (slot x)
  | .move x y => transfer c pc (slot x) (slot y) fail

def checked (d : Scheme) (slot : String → Nat) (c : Bytes) (r : Table) :=
  r.valid d c && d.methods.all fun m => body slot c (r.pc m+11) r.fail m

theorem Table.refines {rep : Representation}
    (table : r.valid d c = true)
    (handler : ∀ m i, Accepts d i m →
      Path c i {} (r.paid i + 27) ⟨r.pc m+11,[sig i],[]⟩ →
        Handles d rep c i m) :
    Refines d rep c := by
  intro i e s st good model
  cases eq : r.find i with
  | none =>
    have no : ∀ m, ¬Accepts d i m := by
      intro m h
      have exists_ := (Table.classify table).mpr h
      rw [eq] at exists_
      contradiction
    exact .inl ⟨no,Table.deny table no e s⟩
  | some m =>
    have accepted := (Table.classify table).mp eq
    exact .inr ⟨m,accepted,fun _ j => Table.unique table j accepted,
      handler m i accepted (Table.accept table accepted) e s st good model⟩

theorem compile (ok : d.Valid) (l : Layout d slot) (check : checked d slot c r = true) :
    Refines d (direct d slot) c := by
  obtain ⟨table,all⟩ := Bool.and_eq_true_iff.mp check
  apply Table.refines table
  intro m i accepted path
  have bytes := List.all_eq_true.mp all m accepted.1
  cases m with
  | mk name op =>
    cases op with
    | read x => exact readPath ok accepted.1 path bytes
    | move x y =>
      exact movePath (fail := r.fail) ok l accepted.1 path bytes (Table.components table).2.1

end FormalEVM.Proof.Inventory
