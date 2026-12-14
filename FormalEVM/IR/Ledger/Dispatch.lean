import FormalEVM.IR.Ledger.Flow

namespace FormalEVM.IR.Ledger
open EVM Region DSL.Ledger
open Token (arg)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def selectorOf (m : Entry) := methodID m.method.toSignature.canonical
def lengthOf (m : Entry) := 4 + 32 * m.method.inputs.length

/-- All ABI conditions are independent of the search strategy and byte positions. -/
def Accepts (d : Scheme) (i : Input) (m : Entry) :=
  m ∈ d.rows ∧ sig i = selectorOf m ∧ allowed (lengthOf m) i ∧
    m.op.Clean (arg i 4) (arg i 36)

structure Table where
  positions : List (String × Nat)
  fail : Nat

def Table.pc (r : Table) (m : Entry) := (r.positions.lookup m.name).getD 0

/-- The 18-entry bound keeps the maximum linear search inside the
    reusable 512 gas budget, including dirty-address checks. -/
def Table.check (r : Table) (d : Scheme) (client : Bytes) :=
  let c := image client
  decide (d.rows.length ≤ 18) && reject c r.fail &&
    dispatch selectorOf r.pc c r.fail tablePC d.rows &&
    d.rows.all (fun m => decide (lookup selectorOf (selectorOf m) d.rows = some m) &&
      gate c (r.pc m) (lengthOf m) 9 && bind c (r.pc m+11) (d.grant.getD 0) m.op)

variable {r : Table} {d : Scheme} {client : Bytes} {i : Input} {m : Entry}

theorem Table.checked (ok : r.check d client = true) :
    d.rows.length ≤ 18 ∧ reject (image client) r.fail = true ∧
    dispatch selectorOf r.pc (image client) r.fail tablePC d.rows = true ∧
    ∀ m ∈ d.rows, lookup selectorOf (selectorOf m) d.rows = some m ∧
      gate (image client) (r.pc m) (lengthOf m) 9 = true ∧
      bind (image client) (r.pc m+11) (d.grant.getD 0) m.op = true := by
  simpa only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc] using ok

theorem Table.unique {n : Entry} (ok : r.check d client = true) (hm : Accepts d i m)
    (hn : Accepts d i n) : m = n := by
  have all := (checked ok).2.2.2
  have a := (all m hm.1).1
  rw [← hm.2.1,hn.2.1,(all n hn.1).1] at a
  exact (Option.some.inj a).symm

private theorem bounded (x : Nat) (ms : List Entry) :
    charge selectorOf x ms ≤ 22 * ms.length := by
  induction ms with
  | nil => simp [charge]
  | cons m ms ih =>
    simp only [charge,List.length_cons]
    split <;> omega

theorem Table.accept (ok : r.check d client = true) (h : Accepts d i m)
    (e : Storage.Env) (s : Storage.State) :
    Reached (image client) i e s 512 ⟨finish client (r.pc m+11) m.op,stack i m.op,[]⟩ s := by
  obtain ⟨size,_,valid,all⟩ := checked ok
  obtain ⟨sel,g,b⟩ := all m h.1
  have routeP := route (i := i) selectorOf r.pc d.rows (x := sig i) valid
  rw [← h.2.1] at sel
  rw [sel] at routeP
  have test := guard (i := i) (x := sig i) g (rejected client)
  rw [ite_eq_left h.2.2.1] at test
  have tail := prepare i e s m.op b
  rw [ite_eq_left ((clean m.op i).mpr h.2.2.2)] at tail
  refine ReachedFrom.start (Storage.join (Storage.join (headerPath client i e s)
    (Storage.Path.ofPure (routeP.trans test))) tail) ?_
  have := maxFee m.op
  have := bounded (sig i) d.rows
  omega

theorem Table.deny (ok : r.check d client = true) (bad : ∀ j, ¬Accepts d i j)
    (e : Storage.Env) (s : Storage.State) :
    ∃ cost, cost ≤ 512 ∧ ∀ gas, Storage.run (image client) i e gas s = denied s cost gas := by
  obtain ⟨size,fail,valid,all⟩ := checked ok
  have bound := bounded (sig i) d.rows
  have p := Storage.join (headerPath client i e s)
    (Storage.Path.ofPure (route selectorOf r.pc d.rows valid))
  cases eq : lookup selectorOf (sig i) d.rows with
  | none =>
    rw [eq] at p
    exact ⟨_,by omega,abort fail (by simp) p⟩
  | some m =>
    rw [eq] at p
    have mem := List.mem_of_find?_eq_some eq
    have truth := List.find?_some eq
    have tagEq := of_decide_eq_true truth
    obtain ⟨_,g,b⟩ := all m mem
    have test := guard (i := i) (x := sig i) g (rejected client)
    by_cases yes : allowed (lengthOf m) i
    · rw [ite_eq_left yes] at test
      have dirty : Token.dirty (tag m.op) i ≠ 0 :=
        fun ok => bad m ⟨mem,tagEq,yes,(clean m.op i).mp ok⟩
      have tail := prepare i e s m.op b
      rw [ite_eq_right dirty] at tail
      have lim : (stack i m.op).length ≤ 1022 := by cases m.op <;> simp [stack]
      have := maxFee m.op
      exact ⟨_,by omega,abort (rejected client) lim
        (Storage.join (Storage.join p (Storage.Path.ofPure test)) tail)⟩
    · rw [ite_eq_right yes] at test
      exact ⟨_,by omega,abort (rejected client) (by simp) (Storage.join p (Storage.Path.ofPure test))⟩
end FormalEVM.IR.Ledger
