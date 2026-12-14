import FormalEVM.IR.Checked.Batch

/-! Reorder (and, for identical expressions, deduplicate) the arguments
    between a checked batch and an iteration without changing its result. -/
namespace FormalEVM.IR.Checked.Wiring
open DSL.Checked (Expr Prepared gather iterateTo)

def covers (formal physical : List Expr) : Bool :=
  decide (physical.length ≤ formal.length) &&
    formal.all (physical.contains ·) && physical.all (formal.contains ·)

def positions (formal physical : List Expr) : List Nat :=
  0 :: formal.map (fun e => physical.idxOf e + 1)

variable {formal physical : List Expr} {a : List Nat}

theorem reorder (ok : covers formal physical = true) (v : Nat) :
    Loop.Reads (positions formal physical) (v :: vals a formal) (v :: vals a physical) := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at ok
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [positions, vals,List.getElem?_cons_succ,List.getElem?_map]
    cases left : formal[j]? with
    | none =>
      have le := List.getElem?_eq_none_iff.mp left
      have short := ok.1.1
      simp [List.getElem?_eq_none (l:=physical) (i:=formal.length) short]
    | some e =>
      have mem := ok.1.2 e (List.mem_of_getElem? left)
      have lt := List.idxOf_lt_length_of_mem mem
      have h : physical[physical.idxOf e]? = some e :=
        List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
      simp [h]

theorem same {e : Expr} {k eps : Nat}
    (ok : covers formal physical = true) (v : Nat) :
    iterateTo (Loop.rename (positions formal physical) e) (vals a physical) eps k v =
      iterateTo e (vals a formal) eps k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [iterateTo,iterateTo,Loop.rename_eval (reorder ok v)]
    simp only [ih]

def arrange (s : Prepared) (layout : List Nat) : List Expr :=
  layout.map fun i => s.fixed[i]?.getD (.arg s.names.length)

def body (s : Prepared) (fixed : List Expr) : Expr :=
  Loop.rename (positions s.fixed fixed) s.result

def args (s : Prepared) (fixed : List Expr) := s.seed :: fixed

theorem project (s : Prepared) (ok : covers s.fixed physical = true) (a : List Nat) :
    s.eval a = gather a (args s physical) >>=
      fun xs => Loop.result s.limit (body s physical) xs s.epsilon := by
  have h := ok
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  have both : Known a s.fixed ↔ Known a physical :=
    ⟨fun left x hx => left x (h.2 x hx), fun right x hx => right x (h.1.2 x hx)⟩
  simp only [DSL.Checked.Prepared.eval,args,gather]
  cases ev : s.seed.eval a with
  | none => rfl
  | some v =>
    by_cases ready : Known a s.fixed
    · rw [(Batch.values ready).1,(Batch.values (both.mp ready)).1]
      exact (same (a:=a) (e:=s.result) (eps:=s.epsilon) (k:=s.limit) ok v).symm
    · cases fs : gather a s.fixed with
      | some _ => exact (ready (Batch.known fs)).elim
      | none =>
        cases ps : gather a physical with
        | some _ => exact (ready (both.mpr (Batch.known ps))).elim
        | none => rfl

end FormalEVM.IR.Checked.Wiring
