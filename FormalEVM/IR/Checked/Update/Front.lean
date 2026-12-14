import FormalEVM.IR.Checked.Update.Filter

/-! Propagate necessary conditions across arbitrary checked iterations.
    A successful update evaluates every keep expression, every seed, every
    fixed argument, and every output. A solver body need not be evaluated. -/
namespace FormalEVM.IR.Checked.Update.Filter
open DSL.Checked

variable {args xs ys : List Nat} {env : List Fact} {es : List Expr}

private theorem gathered (h : Known args xs env) (ok : gather xs es = some ys) :
    Accepts args (es.flatMap (conditions env)) ∧ Known args ys (es.map (atom env)) := by
  induction es generalizing ys with
  | nil => simp [gather] at ok; subst ys; exact ⟨by simp [Accepts], .nil⟩
  | cons e es ih =>
    cases he : e.eval xs <;> cases hs : gather xs es <;> simp [gather,he,hs] at ok
    subst ys
    have tail := ih hs
    exact ⟨append (strict h he) tail.1,.cons (atom_holds h he) tail.2⟩

def trace (es : List Expr) : List Stage → List Fact → List Guard
  | [], env => es.flatMap (conditions env)
  | s::ss, env =>
    (s.solve.seed :: s.solve.fixed).flatMap (conditions env) ++
    s.keep.flatMap (conditions env) ++
    trace es ss (.minimum 0 :: s.keep.map (atom env))

theorem traced {ss : List Stage} (h : Known args xs env)
    (ok : Update.run es ss xs = some ys) : Accepts args (trace es ss env) := by
  induction ss generalizing xs env with
  | nil => exact (gathered h ok).1
  | cons s ss ih =>
    cases run : s.eval xs <;> simp [Update.run,run] at ok
    cases hk : gather xs s.keep <;> cases hd : s.solve.eval xs <;> simp [Stage.eval,hk,hd] at run
    cases fixed : gather xs (s.solve.seed :: s.solve.fixed) <;> simp [Prepared.eval,fixed] at hd
    have keep := gathered h hk
    subst_vars
    exact append (append (gathered h fixed).1 keep.1) (ih (.cons (Nat.zero_le _) keep.2) ok)

private theorem of_get (size : xs.length = env.length)
    (each : ∀ k, (h : k < xs.length) → Fact.holds args xs[k] env[k]) : Known args xs env := by
  induction xs generalizing env with
  | nil => cases env <;> simp at size; exact .nil
  | cons x xs ih =>
    cases env with
    | nil => simp at size
    | cons f fs =>
      exact .cons (each 0 (by simp)) (ih (by simpa using size)
        (fun k lt => each (k+1) (by simp [lt])))

def initial (pre n : Nat) :=
  List.replicate pre (Fact.minimum 0) ++ (List.range n).map Fact.param

theorem start (pre args : List Nat) :
    Known args (pre ++ args) (initial pre.length args.length) := by
  unfold initial
  refine of_get (by simp) ?_
  intro k lt
  by_cases left : k < pre.length
  · rw [List.getElem_append_left left,List.getElem_append_left (by simp [left]),List.getElem_replicate]
    exact Nat.zero_le _
  · have h : pre.length ≤ k := Nat.le_of_not_gt left
    rw [List.getElem_append_right h,List.getElem_append_right (by simpa using h), List.getElem_map, List.getElem_range,
      List.length_replicate]
    simp [Fact.holds, List.getElem?_eq_getElem (show k-pre.length < args.length by simp at lt; omega)]

def eligible : Guard → Bool
  | .different i j => decide (i < 16 ∧ j < 15)
  | .bits i _ => decide (i < 16)

def active (d : Update) : List Guard :=
  let pre := d.fields.length + (if d.timed then 1 else 0)
  ((trace d.outputs d.stages (initial pre d.names.length)).filter eligible).eraseDups

theorem necessary {d : Update} {fields : List Nat} {time : Nat}
    (size : fields.length = d.fields.length) (count : args.length = d.names.length)
    (ok : d.eval fields time args = some ys) : (active d).all (Guard.accepts args) = true := by
  have h := start (fields ++ (if d.timed then [time] else [])) args
  rw [List.length_append,size,count,show (if d.timed then [time] else []).length = (if d.timed then 1 else 0) by split <;> rfl] at h
  rw [List.all_eq_true]
  exact fun guard present => traced h ok guard
    (List.mem_filter.mp (List.mem_eraseDups.mp present)).1

/-- Any refusal introduced by the prefilter is required by the source
    independently of timestamp, storage contents or the iteration count. -/
theorem refused {d : Update} {fields : List Nat} (time : Nat)
    (size : fields.length = d.fields.length) (count : args.length = d.names.length)
    (bad : (active d).all (Guard.accepts args) ≠ true) : d.eval fields time args = none := by
  cases ok : d.eval fields time args with
  | none => rfl
  | some => exact (bad (necessary size count ok)).elim

end FormalEVM.IR.Checked.Update.Filter
