import FormalEVM.DSL.Source.Prepared
import FormalEVM.IR.Checked.Replacement

/-! Multi-result expression checking. A compiler may share a common
    subexpression across all outgoing words and choose their physical order. -/
namespace FormalEVM.IR.Checked.Batch
open DSL.Checked (Expr gather)
open EVM

/-- Dummy multiplication by zero gives a strict witness containing every
    required subexpression. Its value cannot itself overflow. This expression
    is used in the checker only and contributes no instructions. -/
def witness : List Expr → Expr
  | [] => .lit 0
  | e::es => .bin .mul e (witness es)

def acceptsExact (out : List Expr) : List Step → List Expr → Bool
  | [], s => decide (s = out)
  | op::rest, s => match op.symbol (witness out) s with
    | none => false
    | some t => acceptsExact out rest t

variable {a : List Nat} {es fixed s : List Expr}

theorem values (ok : Known a es) : gather a es = some (vals a es) ∧
    (witness es).eval a = some 0 := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨g,w⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem e hx))
    have first := ok e (by simp)
    cases h : e.eval a with
    | none => contradiction
    | some n =>
      constructor
      · change _ = some (val a e :: vals a es)
        simp [gather,g,h,val]
      · simp [witness,Expr.eval,w,h,DSL.Checked.Bin.eval,DSL.Checked.mul]

theorem known {xs : List Nat} (got : gather a es = some xs) : Known a es := by
  induction es generalizing xs with
  | nil => simp [Known]
  | cons e es ih =>
    rw [gather] at got
    obtain ⟨n,ev,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨ns,tail,_⟩ := Option.bind_eq_some_iff.mp more
    intro t ht
    rcases List.mem_cons.mp ht with rfl|mem
    · simp [ev]
    · exact ih tail t mem

private theorem exactRun {steps : List Step} (ok : acceptsExact es steps s = true) (live : Known a s) :
    Ops.run (steps.map Step.op) (vals a s) = gather a es := by
  induction steps generalizing s with
  | nil =>
    simp [acceptsExact] at ok
    subst s
    exact (values live).1.symm
  | cons o ops ih =>
    rw [acceptsExact] at ok
    cases step : o.symbol (witness es) s with
    | none => simp [step] at ok
    | some t =>
      simp [step] at ok
      simp only [List.map_cons,Ops.run,Op.run_eq]
      rcases Step.advance step live with ⟨go,h⟩|⟨stop,bad⟩
      · rw [go]
        exact ih ok h
      · rw [stop]
        cases ev : gather a es with
        | none => rfl
        | some xs => simp [(values (known ev)).2] at bad

/-- The final symbols may share reduced subexpressions. The original
    output order, multiplicity and strict failure semantics remain fixed. -/
def accepts (out : List Expr) (plan : List Step) (stack : List Expr) : Bool :=
  acceptsExact out plan stack ||
    (decide (out.map Expr.fold ≠ out) && acceptsExact (out.map Expr.fold) plan stack)

private theorem gather_fold (a : List Nat) (es : List Expr) :
    gather a (es.map Expr.fold) = gather a es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,gather,Expr.eval_fold,ih]

theorem reflects {steps : List Step} (ok : accepts es steps s = true) (live : Known a s) :
    Ops.run (steps.map Step.op) (vals a s) = gather a es := by
  rcases Bool.or_eq_true_iff.mp ok with direct | reduced
  · exact exactRun direct live
  · simpa only [gather_fold] using exactRun (Bool.and_eq_true_iff.mp reduced).2 live

theorem length {xs : List Nat} (got : gather a es = some xs) : xs.length = es.length := by
  rw [Option.some.inj (got.symm.trans (values (known got)).1)]
  simp [vals]

/-- Exact prefix path through all successes and all intermediate failures. -/
theorem path {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat}
    {pc reject : Nat} {steps : List Step}
    (valid : reject ∈ jumpdests c) (room : tail.length + 24 ≤ 1024) (words : Words a)
    (ok : Cursor.check c reject pc a.length (steps.map Step.op) = true)
    (shape : accepts es steps (inputs a.length) = true) :
    Runs c i m tail reject pc a (Ops.stop reject pc (steps.map Step.op))
      (Ops.gas reject (steps.map Step.op) a) (gather a es) := by
  have run := Ops.path (i:=i) (m:=m) valid room words ((Cursor.check_eq ..).trans ok)
  have eq := reflects shape (initial a).1
  rw [(initial a).2] at eq
  rw [eq] at run
  exact run

end FormalEVM.IR.Checked.Batch
