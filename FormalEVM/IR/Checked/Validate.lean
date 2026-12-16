import FormalEVM.DSL.Checked.Fold
import FormalEVM.IR.Checked.Symbolic
import FormalEVM.IR.Checked.End
import FormalEVM.IR.Checked.World

/-! Generic translation-validation certificate. The hint is untrusted,
    and neither stack scheduling nor gas optimization is part of the
    trusted arithmetic definition. -/
namespace FormalEVM.IR.Checked
open DSL.Checked (Expr)
open EVM

def exactTo (e : Expr) (keep : List Expr) : List Step → List Expr → Bool
  | [], s => decide (s = e::keep)
  | o :: rest, s => match o.symbol e s with
    | none => false
    | some next => exactTo e keep rest next

def inputs (arity : Nat) := (List.range arity).map Expr.arg

private theorem exactRun {e : Expr} {keep : List Expr} {a : List Nat} {plan : List Step} {s : List Expr}
    (ok : exactTo e keep plan s = true) (known : Known a s) :
    Ops.run (plan.map Step.op) (vals a s) = (do let n ← e.eval a; return n :: vals a keep) := by
  induction plan generalizing s with
  | nil =>
    simp [exactTo] at ok
    subst s
    have h := known e (by simp)
    change some ((e.eval a).getD 0 :: vals a keep) = _
    cases he : e.eval a <;> first | contradiction | rfl
  | cons o os ih =>
    rw [exactTo] at ok
    cases step : o.symbol e s with
    | none => simp [step] at ok
    | some t =>
      simp [step] at ok
      simp only [List.map_cons,Ops.run,Op.run_eq]
      rcases Step.advance step known with ⟨go,h⟩|⟨stop,bad⟩
      · rw [go]
        exact ih ok h
      · rw [stop,bad]; rfl

/-- Keep existing plans valid. Only retry on a strictly changed tree. -/
def acceptsTo (e : Expr) (keep : List Expr) (plan : List Step) (s : List Expr) : Bool :=
  exactTo e keep plan s || (decide (e.fold ≠ e) && exactTo e.fold keep plan s)

def accepts (e : Expr) := acceptsTo e []

theorem reflectsTo {e : Expr} {keep : List Expr} {a : List Nat} {plan : List Step} {s : List Expr}
    (ok : acceptsTo e keep plan s = true) (known : Known a s) :
    Ops.run (plan.map Step.op) (vals a s) = (do let n ← e.eval a; return n :: vals a keep) := by
  rcases Bool.or_eq_true_iff.mp ok with direct | reduced
  · exact exactRun direct known
  · simpa only [Expr.eval_fold] using exactRun (Bool.and_eq_true_iff.mp reduced).2 known

theorem reflects {e : Expr} {a : List Nat} {plan : List Step} {s : List Expr}
    (ok : accepts e plan s = true) (known : Known a s) :
    Ops.run (plan.map Step.op) (vals a s) = (do let n ← e.eval a; return [n]) :=
  reflectsTo (keep:=[]) ok known

theorem initial (a : List Nat) : Known a (inputs a.length) ∧ vals a (inputs a.length) = a := by
  constructor
  · intro e h
    simp [inputs] at h
    obtain ⟨i,lt,rfl⟩ := h
    simp [Expr.eval,lt]
  · apply List.ext_getElem
    · simp [inputs,vals]
    · intro i _ lt
      simp [vals,inputs,val,Expr.eval,lt]

def check (code : Bytes) (pc reject arity : Nat) (e : Expr) (plan : List Step) : Bool :=
  decide (arity ≤ 18 ∧ reject ∈ jumpdests code) &&
  label code pc && finish code reject (pc+1) arity (plan.map Step.op) &&
  accepts e plan (inputs arity)

def gas (reject : Nat) (e : Expr) (plan : List Step) (a : List Nat) :=
  1 + finishGas reject (plan.map Step.op) a (e.eval a)

variable {code : Bytes} {pc reject ret arity : Nat} {e : Expr} {plan : List Step}
  {a tail : List Nat} {i : Input} {m : EVM.Bytes}

theorem sound (ok : check code pc reject arity e plan = true)
    (count : a.length = arity) (words : Words a)
    (target : ret ∈ jumpdests code) (room : tail.length + 25 ≤ 1024) :
    Returned code i m tail reject ret pc a (gas reject e plan a) (e.eval a) := by
  subst arity
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨limit,valid⟩,entry⟩,endPC⟩,symbolic⟩ := ok
  have ⟨known,eq⟩ := initial a
  have reflect := reflects symbolic known
  rw [eq] at reflect
  exact (ended endPC valid target room words reflect).before (label.path entry (by simp;omega))

open World World.Execution

theorem execute {p : Process} (ok : check (image p) pc reject arity e plan = true)
    (cpu : p.cpu = ⟨pc,a++ret::tail,m⟩) (count : a.length = arity) (words : Words a)
    (deny : Gate.Deny (image p) reject) (target : ret ∈ jumpdests (image p))
    (room : tail.length + 25 ≤ 1024) (j : State) :
    Execution.eval j p = dispatch j p ret tail (gas reject e plan a) (e.eval a) :=
  (sound ok count words target room).eval cpu deny j

end FormalEVM.IR.Checked
