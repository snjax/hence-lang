import FormalEVM.Proof.Inventory.Layout
import FormalEVM.IR.Guard
import FormalEVM.EVM.Keccak

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory

def selectorOf (m : Entry) := methodID m.method.toSignature.canonical

def lengthOf (m : Entry) := 4 + 32 * m.method.inputs.length

/-- The ABI accepts trailing data and enforces nonpayability on both paths. -/
def Accepts (d : Scheme) (i : Input) (m : Entry) :=
  m ∈ d.methods ∧ sig i = selectorOf m ∧ allowed (lengthOf m) i

structure Table where
  rows : List Entry
  pc : Entry → Nat
  fail : Nat

def Table.valid (r : Table) (d : Scheme) (c : Bytes) :=
  header c && reject c r.fail && dispatch selectorOf r.pc c r.fail 5 r.rows &&
    r.rows.all (fun m => decide (m ∈ d.methods)) &&
    d.methods.all (fun m => decide (lookup selectorOf (selectorOf m) r.rows = some m) &&
      gate c (r.pc m) (lengthOf m) r.fail)

def Table.paid (r : Table) (i : Input) := 11 + charge selectorOf (sig i) r.rows

def Table.find (r : Table) (i : Input) : Option Entry :=
  (lookup selectorOf (sig i) r.rows).filter fun m => decide (allowed (lengthOf m) i)

variable {r : Table} {d : Scheme} {c : Bytes} {i : Input} {m : Entry}

theorem Table.components (ok : r.valid d c = true) :
    header c = true ∧ reject c r.fail = true ∧ dispatch selectorOf r.pc c r.fail 5 r.rows = true ∧
    (∀ j ∈ r.rows, j ∈ d.methods) ∧
    (∀ j ∈ d.methods, lookup selectorOf (selectorOf j) r.rows = some j ∧
      gate c (r.pc j) (lengthOf j) r.fail = true) := by
  simpa only [Table.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc] using ok

theorem Table.classify (ok : r.valid d c = true) :
    r.find i = some m ↔ Accepts d i m := by
  obtain ⟨_,_,_,sub,selected⟩ := components ok
  constructor
  · intro h
    unfold Table.find at h
    cases eq : lookup selectorOf (sig i) r.rows with
    | none => simp [eq] at h
    | some j =>
      have row := sub _ (List.mem_of_find?_eq_some eq)
      have truth := List.find?_some eq
      have tagEq := of_decide_eq_true truth
      simp [eq] at h
      obtain ⟨rfl,legal⟩ := h
      exact ⟨row,tagEq,legal⟩
  · rintro ⟨row,tagEq,legal⟩
    simp [Table.find,tagEq,(selected m row).1,legal]

theorem Table.unique {n : Entry} (ok : r.valid d c = true) (hm : Accepts d i m)
    (hn : Accepts d i n) : m = n :=
  Option.some.inj (((classify ok).mpr hm).symm.trans ((classify ok).mpr hn))

theorem Table.accept (ok : r.valid d c = true) (h : Accepts d i m) :
    Path c i {} (r.paid i + 27) ⟨r.pc m+11,[sig i],[]⟩ := by
  obtain ⟨head,fail,checked,_,selected⟩ := components ok
  have run := start (i := i) selectorOf r.pc r.rows head checked
  obtain ⟨eq,arm⟩ := selected _ h.1
  have target : lookup selectorOf (sig i) r.rows = some m := (congrArg
    (fun x => lookup selectorOf x r.rows) h.2.1).trans eq
  rw [target] at run
  have g := guard (i := i) (x := sig i) arm fail
  rw [ite_eq_left h.2.2] at g
  exact run.trans g

theorem Table.deny (ok : r.valid d c = true) (bad : ∀ j, ¬Accepts d i j)
    (e : Storage.Env) (s : Storage.State) :
    ∃ fee, ∀ gas, Storage.run c i e gas s = denied s fee gas := by
  obtain ⟨head,fail,checked,sub,selected⟩ := components ok
  have run := start (i := i) selectorOf r.pc r.rows head checked
  cases eq : lookup selectorOf (sig i) r.rows with
  | none =>
    rw [eq] at run
    exact ⟨_,abort fail (by simp) (Storage.Path.ofPure run)⟩
  | some m =>
    rw [eq] at run
    have row := sub _ (List.mem_of_find?_eq_some eq)
    have truth := List.find?_some eq
    have tagEq := of_decide_eq_true truth
    have illegal : ¬allowed (lengthOf m) i := fun allowed => bad m ⟨row,tagEq,allowed⟩
    have g := guard (i := i) (x := sig i) (selected _ row).2 fail
    rw [ite_eq_right illegal] at g
    exact ⟨_,abort fail (by simp) (Storage.Path.ofPure (run.trans g))⟩

end FormalEVM.Proof.Inventory
