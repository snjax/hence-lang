import FormalEVM.DSL.Service.Conjunction
import FormalEVM.DSL.Service.Semantics

/-! Check each run of independent predicates in the frame where it executes.
    Branches, effects, typed failures and outputs keep their exact order. -/
namespace FormalEVM.DSL.Service.PrefixEquiv
open Conjunction (plain)

abbrev sameBlock := Conjunction.sameBlock

def agrees : Body → Body → Bool
  | .finish xs vs, .finish ys ws => sameBlock xs ys && decide (vs = ws)
  | .branch xs t a b, .branch ys u d e =>
    sameBlock xs ys && decide (t = u) && agrees a d && agrees b e
  | _, _ => false

def matchesEntry (actual model : Entry) : Bool :=
  decide (actual.name = model.name ∧ actual.inputs = model.inputs ∧
    actual.outputs = model.outputs ∧ actual.payable = model.payable) &&
    agrees actual.body model.body

def pass (c : Context) : Action → Bool
  | .rule ⟨[], .check p⟩ none => (p.eval c).isSome
  | .rule ⟨[], .require p none⟩ none => decide (p.eval c = some 1)
  | _ => false

/-- A rule drains the frame trace into the service trace, even for a
    read-only action. This is idempotent and leaves responses untouched. -/
private def drain (f : Execution) : Execution :=
  {f with frame := {f.frame with trace := []}, trace := f.trace ++ f.frame.trace.map liftEffect}

private theorem step {a : Action} (ok : plain a = true)
    (c : Context) (f : Execution) (live : f.frame.stopped = none) :
    Execution.step c f a = some (if pass {c with responses := f.frame.responses} a
      then drain f else (drain f).fail) := by
  unfold plain at ok
  split at ok <;> try contradiction
  · rename_i p
    cases h : p.eval {c with responses := f.frame.responses} <;>
      simp [Execution.step,Frame.step,Frame.apply,enabled,live,pass,h,drain,Execution.fail,Frame.fail]
  · rename_i p
    cases h : p.eval {c with responses := f.frame.responses} with
    | none =>
      simp [Execution.step,Frame.step,Frame.apply,enabled,live,pass,h,drain,Execution.fail,Frame.fail]
    | some n =>
      match n with
      | 0 | 1 | _+2 =>
        simp [Execution.step,Frame.step,Frame.apply,enabled,live,pass,h,drain,Execution.fail,
          Frame.fail,Failure.fromNotice]

private theorem stopped (xs : List Action) (c : Context) (f : Execution)
    (h : f.frame.stopped.isSome = true) :
    xs.foldlM (Execution.step c) f = some f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.foldlM_cons,Execution.step,h,ih]

private theorem front (xs : List Action) (c : Context) (f : Execution)
    (live : f.frame.stopped = none) :
    xs.foldlM (Execution.step c) f =
      if (xs.takeWhile plain).all (pass {c with responses := f.frame.responses}) then
        (xs.dropWhile plain).foldlM (Execution.step c)
          (if (xs.takeWhile plain).isEmpty then f else drain f)
      else some (drain f).fail := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    by_cases ok : plain a = true
    · rw [List.foldlM_cons,step ok c f live]
      cases h : pass {c with responses := f.frame.responses} a with
      | false => simpa [ok,h] using stopped xs c (drain f).fail rfl
      | true =>
        have tail := ih (drain f) live
        simpa [ok,h,drain] using tail
    · simp [ok]

/-- Starting from a service entry, a successful read-only prefix leaves
    the initial frame untouched. Reuse the same semantics for early exits. -/
theorem initial_fold (xs : List Action) (c : Context) (rs : List Answer) :
    xs.foldlM (Execution.step c) {pending := rs} =
      if (xs.takeWhile plain).all (pass {c with responses := []}) then
        (xs.dropWhile plain).foldlM (Execution.step c) {pending := rs}
      else some ({pending := rs} : Execution).fail := by
  simpa [drain] using front xs c {pending := rs} rfl

private theorem front_fold {xs ys : List Action}
    (pq : xs.takeWhile plain ⊆ ys.takeWhile plain) (qp : ys.takeWhile plain ⊆ xs.takeWhile plain)
    (c : Context) (f : Execution)
    (tail : ∀ g, (xs.dropWhile plain).foldlM (Execution.step c) g =
      (ys.dropWhile plain).foldlM (Execution.step c) g) :
    xs.foldlM (Execution.step c) f = ys.foldlM (Execution.step c) f := by
  cases live : f.frame.stopped with
  | some _ => rw [stopped xs c f (by simp [live]),stopped ys c f (by simp [live])]
  | none =>
    have empty : xs.takeWhile plain = [] ↔ ys.takeWhile plain = [] :=
      ⟨fun e => List.eq_nil_of_subset_nil (e ▸ qp),fun e => List.eq_nil_of_subset_nil (e ▸ pq)⟩
    rw [front xs c f live,front ys c f live,tail]
    simp only [List.isEmpty_iff,empty,List.all_eq_true]
    congr 1
    exact propext ⟨fun all a mem => all a (qp mem),fun all a mem => all a (pq mem)⟩

private theorem sameRuns_fold {fuel : Nat} {xs ys : List Action}
    (h : Conjunction.sameRuns fuel xs ys = true) (c : Context) (f : Execution) :
    xs.foldlM (Execution.step c) f = ys.foldlM (Execution.step c) f := by
  induction fuel generalizing xs ys f with
  | zero => contradiction
  | succ fuel ih =>
    simp only [Conjunction.sameRuns,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨pq,qp⟩,rest⟩ := h
    apply front_fold pq qp c f
    intro g
    generalize xs.dropWhile plain = us at rest ⊢
    generalize ys.dropWhile plain = vs at rest ⊢
    cases us <;> cases vs <;> try contradiction
    · rfl
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
      obtain ⟨rfl,next⟩ := rest
      simp only [List.foldlM_cons,ih next]

theorem sameBlock_fold {xs ys : List Action} (h : sameBlock xs ys = true)
    (c : Context) (f : Execution) :
    xs.foldlM (Execution.step c) f = ys.foldlM (Execution.step c) f :=
  sameRuns_fold (fuel := xs.length+1) h c f

theorem finish {xs ys : List Action} (h : sameBlock xs ys = true)
    (values : List Expr) (ts : List Ty) (c : Context) (f : Execution) :
    (Body.finish xs values).run ts c f = (Body.finish ys values).run ts c f := by
  simp only [Body.run,sameBlock_fold h]

private theorem run {actual model : Body} (h : agrees actual model = true)
    (ts : List Ty) (c : Context) (f : Execution) :
    actual.run ts c f = model.run ts c f := by
  induction actual generalizing model f with
  | finish xs vs =>
    cases model <;> simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
    · obtain ⟨same,rfl⟩ := h
      rw [Body.run,Body.run,sameBlock_fold same]
    · contradiction
  | branch xs t a b ihA ihB =>
    cases model <;> simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
    · contradiction
    · obtain ⟨⟨⟨same,rfl⟩,left⟩,right⟩ := h
      simp only [Body.run,sameBlock_fold same,ihA left,ihB right]

theorem agrees_run {actual model : Body} (h : agrees actual model = true)
    (ts : List Ty) (c : Context) (rs : List Answer) :
    actual.run ts c {pending := rs} = model.run ts c {pending := rs} :=
  run h ts c _

theorem execute {actual model : Entry} (h : matchesEntry actual model = true)
    (v : Nat) (c : Context) (rs : List Answer) :
    actual.execute v c rs = model.execute v c rs := by
  simp only [matchesEntry,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,inputs,outputs,payable⟩,body⟩ := h
  simp only [Entry.execute,inputs,outputs,payable,agrees_run body]

end FormalEVM.DSL.Service.PrefixEquiv
