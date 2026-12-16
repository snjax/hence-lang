import FormalEVM.IR.Checked.Loop

/-! Translation validation for replacing a checked loop inside an existing
    routine. A reference schedule is a *semantic* witness only. The actual
    schedule and byte ranges are checked separately by Loop.check. -/

namespace FormalEVM.IR.Checked.Loop
open DSL.Checked (Expr Solver iterateTo)

/-- Adapt a method's parameter order to the physical stack after a prefix. -/
def rename (order : List Nat) : Expr → Expr
  | .arg j => .arg (order[j]?.getD order.length)
  | .lit n => .lit n
  | .bin b x y => .bin b (rename order x) (rename order y)
  | .test b x y => .test b (rename order x) (rename order y)

def Reads (order formal physical : List Nat) : Prop :=
  ∀ j : Nat, formal[j]? = physical[order[j]?.getD order.length]?

theorem rename_eval {args xs order : List Nat} (h : Reads order args xs) (e : Expr) :
    (rename order e).eval xs = e.eval args := by
  induction e with
  | arg n => exact (h n).symm
  | lit n => rfl
  | bin b x y hx hy | test b x y hx hy => simp only [rename, Expr.eval, hx, hy]

/-- Use opcodes in their given operand order. Execution equality below
    explicitly requires that conversion preserved all reference operations. -/
def witness (ops : List Op) : List Step :=
  ops.map fun op => match op with
    | .dup n => .dup n
    | .swap n => .swap n
    | .pop => .pop
    | .push n => .const 0 n
    | .literal w n => .const w n
    | .bin b => .calc b false
    | .raw .div => .quotient
    | .raw .eq => .test .eq
    | .raw .lt => .test .lt
    | _ => .pop

/-- Reuse the reference schedule's denotation to establish the meaning of
    a parsed expression, including its checked failure set. -/
theorem agrees {xs : List Nat} {e : Expr} {f : Nat → Option Nat}
    {ops : List Op} (ok : keep xs.length e (witness ops) = true)
    (faithful : (witness ops).map Step.op = ops)
    (model : ∀ v, Ops.run ops (v::0::xs) =
      (do let w ← f v; return w::v::0::xs)) (v : Nat) :
    e.eval (v::xs) = f v := by
  have run := preserve (xs:=xs) ok v 0
  rw [faithful, model] at run
  cases hf : f v <;> cases he : e.eval (v::xs) <;> simp [hf,he] at run ⊢
  exact run.symm

/-- The source bytes and the independently chosen schedule. The containing
    protocol fixes the parameter order, cap and tolerance. -/
structure Update where
  source : List Nat
  plan : List Step

def Update.body (u : Update) (order : List Nat) : Expr :=
  match Solver.parse u.source with
  | .ok s => rename order s.result
  | .error _ => .arg order.length

def Update.compatible (u : Update) (arity cap eps : Nat) : Bool :=
  match Solver.parse u.source with
  | .ok s => decide (s.names.length = arity ∧ s.limit = cap ∧ s.epsilon = eps)
  | .error _ => false

/-- An embedded loop has no external selector. Its inputs are positional.
    Compare the strict expression and stopping rule, ignoring binder names. -/
def Update.key (raw : List Nat) : Option (Nat × Nat × Nat × Expr) :=
  (Solver.parse raw).toOption.map fun s => (s.names.length,s.limit,s.epsilon,s.result)

theorem Update.reuse (u : Update) {raw : List Nat} (h : key raw = key u.source) :
    ({u with source := raw} : Update).body = u.body ∧
    ({u with source := raw} : Update).compatible = u.compatible := by
  unfold key at h
  cases a : Solver.parse raw <;> cases b : Solver.parse u.source <;>
    simp [a,b,Except.toOption] at h
  · constructor <;> funext <;> simp [body,compatible,a,b]
  · obtain ⟨arity,cap,eps,e⟩ := h
    constructor <;> funext <;> simp [body,compatible,a,b,arity,cap,eps,e]

theorem Update.source_eval {u : Update} {cap eps : Nat} {args xs order : List Nat}
    (ok : u.compatible order.length cap eps = true)
    (access : ∀ v, Reads order (v::args) (v::xs)) (v : Nat) :
    (Solver.parse u.source).toOption.bind (fun s => s.eval (v::args)) =
      iterateTo (u.body order) xs eps cap v := by
  unfold compatible at ok
  cases h : Solver.parse u.source with
  | error _ => simp [h] at ok
  | ok s =>
    simp only [h,decide_eq_true_eq] at ok
    rw [← ok.2.1, ← ok.2.2]
    simp only [h, Except.toOption, Option.bind_some, Solver.eval, body]
    generalize s.limit = k
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [iterateTo,iterateTo,rename_eval (access v)]
      simp only [ih]

end FormalEVM.IR.Checked.Loop
