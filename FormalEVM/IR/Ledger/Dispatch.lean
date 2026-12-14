import FormalEVM.IR.Ledger.Flow
import FormalEVM.IR.Ledger.Policy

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

def Table.bodyPC (r : Table) (m : Entry) := Policy.endPC (r.pc m+11) m.conditions

/-- The 18-entry bound keeps the maximum linear search inside the
    reusable 512 gas budget, including preconditions and dirty-address checks. -/
def Table.check (r : Table) (d : Scheme) (client : Bytes) :=
  let c := image client
  decide (d.rows.length ≤ 18) && reject c r.fail &&
    dispatch selectorOf r.pc c r.fail tablePC d.rows &&
    d.rows.all (fun m => decide (lookup selectorOf (selectorOf m) d.rows = some m) &&
      gate c (r.pc m) (lengthOf m) 9 &&
      decide (22*d.rows.length + 31*m.conditions.length ≤ 396) &&
      Policy.check c (r.pc m+11) m.conditions && bind c (r.bodyPC m) (d.grant.getD 0) m.op)

variable {r : Table} {d : Scheme} {client : Bytes} {i : Input} {m : Entry}

theorem Table.checked (ok : r.check d client = true) :
    d.rows.length ≤ 18 ∧ reject (image client) r.fail = true ∧
    dispatch selectorOf r.pc (image client) r.fail tablePC d.rows = true ∧
    ∀ m ∈ d.rows, lookup selectorOf (selectorOf m) d.rows = some m ∧
      gate (image client) (r.pc m) (lengthOf m) 9 = true ∧
      22*d.rows.length + 31*m.conditions.length ≤ 396 ∧
      Policy.check (image client) (r.pc m+11) m.conditions = true ∧
      bind (image client) (r.bodyPC m) (d.grant.getD 0) m.op = true := by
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

def entryFee (d : Scheme) (m : Entry) (i : Input) (e : Storage.Env) :=
  23 + (charge selectorOf (sig i) d.rows + 27) +
    Policy.charge e.caller (Policy.args i m.op) m.conditions

/-- Before dereferencing an address the request can fail a pure guard.
    Both this path and rejection by the ABI itself consume no storage. -/
private theorem Table.filtered (schema : d.check = true) (ok : r.check d client = true)
    (mem : m ∈ d.rows) (signature : sig i = selectorOf m) (length : allowed (lengthOf m) i)
    (e : Storage.Env) (s : Storage.State) :
    entryFee d m i e ≤ 446 ∧ Storage.Plain (image client) i e {} s (entryFee d m i e)
      ⟨if m.allowed e.caller (arg i 4) (arg i 36) (arg i 68) then r.bodyPC m else 9,[sig i],[]⟩ s := by
  obtain ⟨size,_,valid,all⟩ := checked ok
  obtain ⟨sel,g,margin,cond,_⟩ := all m mem
  have routeP := route (i := i) selectorOf r.pc d.rows (x := sig i) valid
  rw [← signature] at sel
  rw [sel] at routeP
  have test := guard (i := i) (x := sig i) g (rejected client)
  rw [ite_eq_left length] at test
  have head := Storage.join (headerPath client i e s) (Storage.Path.ofPure (routeP.trans test))
  have pol := Policy.path (i := i) (e := e) (s := s) m.op m.conditions (sig i)
    (Scheme.validEntry schema m mem) cond (of_decide_eq_true (Bool.and_eq_true_iff.mp (rejected client)).2)
  refine ⟨?_,Storage.join head pol⟩
  unfold entryFee
  have := bounded (sig i) d.rows
  have := Policy.bound e.caller (Policy.args i m.op) m.conditions
  omega

theorem Table.refuse (schema : d.check = true) (ok : r.check d client = true)
    (h : Accepts d i m) (e : Storage.Env) (s : Storage.State)
    (no : m.allowed e.caller (arg i 4) (arg i 36) (arg i 68) = false) :
    entryFee d m i e + 5 ≤ 512 ∧
    ∀ gas, Storage.run (image client) i e gas s = denied s (entryFee d m i e + 5) gas := by
  obtain ⟨lim,head⟩ := filtered schema ok h.1 h.2.1 h.2.2.1 e s
  rw [no] at head
  exact ⟨by omega,abort (rejected client) (by simp) head⟩

theorem Table.accept (schema : d.check = true) (ok : r.check d client = true)
    (h : Accepts d i m) (e : Storage.Env) (s : Storage.State)
    (pass : m.allowed e.caller (arg i 4) (arg i 36) (arg i 68) = true) :
    Reached (image client) i e s 512 ⟨finish client (r.bodyPC m) m.op,stack i m.op,[]⟩ s := by
  obtain ⟨lim,head⟩ := filtered schema ok h.1 h.2.1 h.2.2.1 e s
  rw [ite_eq_left pass] at head
  have tail := prepare i e s m.op (((checked ok).2.2.2 m h.1).2.2.2.2)
  rw [ite_eq_left ((clean m.op i).mpr h.2.2.2)] at tail
  refine ReachedFrom.start (Storage.join head tail) ?_
  have := maxFee m.op
  have := bounded (sig i) d.rows
  omega

theorem Table.deny (schema : d.check = true) (ok : r.check d client = true) (bad : ∀ j, ¬Accepts d i j)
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
    obtain ⟨_,g,_,_,b⟩ := all m mem
    have test := guard (i := i) (x := sig i) g (rejected client)
    by_cases yes : allowed (lengthOf m) i
    · obtain ⟨limit,head⟩ := filtered schema ok mem tagEq yes e s
      split at head
      case isFalse => exact ⟨_,by omega,abort (rejected client) (by simp) head⟩
      have dirty : Token.dirty (tag m.op) i ≠ 0 :=
        fun ok => bad m ⟨mem,tagEq,yes,(clean m.op i).mp ok⟩
      have tail := prepare i e s m.op b
      rw [ite_eq_right dirty] at tail
      have lim : (stack i m.op).length ≤ 1022 := by cases m.op <;> simp [stack]
      have := maxFee m.op
      exact ⟨_,by omega,abort (rejected client) lim
        (Storage.join head tail)⟩
    · rw [ite_eq_right yes] at test
      exact ⟨_,by omega,abort (rejected client) (by simp) (Storage.join p (Storage.Path.ofPure test))⟩
end FormalEVM.IR.Ledger
