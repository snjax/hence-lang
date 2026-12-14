import FormalEVM.DSL.Account
import FormalEVM.DSL.Cell.Fold

namespace FormalEVM.DSL.Account

/-- Public committed updates in chronological order. Every pair is
    (immediate caller, ABI input). The result and state are determined
    by the contract, even when many senders are interleaved. -/
inductive Committed (c : Contract) (u : String) (start : State) :
    List (Nat × Nat) → State → Prop
  | nil : Committed c u start [] start
  | write {s t : State} {ys : List (Nat × Nat)} {sender y n : Nat} {static : Bool} {out : Outcome} :
      Committed c u start ys s → y < 2^256 →
      c.admits u {args := [y],sender,read := s,static} [] out t →
      out.result = .success n →
      Committed c u start (ys ++ [(sender,y)]) t

/-- All inputs credited to one account, preserving their relative order. -/
def stream (who : Nat) (ys : List (Nat × Nat)) : List Nat :=
  ys.filterMap fun (sender,y) => if sender = who then some y else none

variable {c : Contract} {slot v u name : String} {g : Bool} {expr : Expr}
  {start s t : State} {sender who y n : Nat} {out : Outcome} {static : Bool}
  {args : List Nat} {ys : List (Nat × Nat)}

/-- Every call other than a successful setter preserves the entire state.
    Includes unknown names, bad argument lists, views and reverted writes. -/
theorem classify (shape : Shape c slot v u expr g)
    (step : c.admits name {args,sender,read := s,static} [] out t)
    (skip : name ≠ u ∨ ∀ n, out.result ≠ .success n) : t = s := by
  have h := step.2.2.2
  by_cases set : name = u
  · subst name
    rw [shape.set] at h
    obtain ⟨p,_,rfl,realized⟩ := h
    cases status : p.result with
    | success n => exact False.elim ((skip.resolve_left (by simp)) n status)
    | failure =>
      simp [Plan.realizes,status] at realized
      exact realized.symm
  by_cases view : name = v
  · subst name
    cases valid : (getter slot v).toSignature.accepts args with
    | true =>
      exact ((Contract.admits_pure_iff shape.valid shape.get rfl valid
        step.2.1 (shape.invariant s)).mp step).2
    | false =>
      rw [shape.get] at h
      obtain ⟨p,exec,rfl,realized⟩ := h
      simp [Method.execute,valid] at exec
      subst p
      exact Eq.symm realized
  have absent : c.method name = none := by
    simp [Contract.method,shape.methods,getter,setter,Ne.symm set,Ne.symm view]
  rw [absent] at h
  exact h.2.2.symm

theorem Shape.effect (shape : Shape c slot v u expr g)
    (step : c.admits u {args,sender,read := s,static} [] out t)
    (ok : out.result = .success n) :
    ∃ y, args = [y] ∧ y < 2^256 ∧
      expr.output .uint {args := [s (.field slot sender),y]} = some n ∧
      t = put s slot sender n := by
  have accepts : (setter slot u expr g).toSignature.accepts args = true := by
    cases valid : (setter slot u expr g).toSignature.accepts args with
    | true => rfl
    | false =>
      have h := step.2.2.2
      rw [shape.set] at h
      obtain ⟨p,exec,rfl,_⟩ := h
      simp [Method.execute,valid] at exec
      subst p
      contradiction
  match args with
  | [] | _ :: _ :: _ => simp [setter,Signature.accepts] at accepts
  | [y] =>
    have ty : Ty.uint.fits y = true := by simpa [setter,Signature.accepts] using accepts
    refine ⟨y,rfl,by simpa [Ty.fits] using ty,?_⟩
    obtain ⟨rfl,rfl⟩ := (update shape step.2.1 ty).mp step
    unfold after
    rw [ok]
    cases h : expr.output .uint {args := [s (.field slot sender),y]} with
    | none =>
      rcases Cell.failure h static g with eq|⟨_,_,_,eq⟩ <;> rw [eq] at ok <;> contradiction
    | some result =>
      rw [Cell.success h] at ok
      split at ok <;> cases ok
      exact ⟨rfl,rfl⟩

/-- Type bounds are obtained from the actual calls. -/
theorem Committed.arguments (h : Committed c u start ys t) :
    ∀ p ∈ ys, p.1 < 2^160 ∧ p.2 < 2^256 := by
  induction h with
  | nil => simp
  | write _ bound step _ ih =>
    intro p member
    rcases List.mem_append.mp member with earlier|here
    · exact ih _ earlier
    · obtain rfl := List.mem_singleton.mp here
      exact ⟨by simpa [Ty.fits] using step.2.1,bound⟩

theorem Committed.frame (history : Committed c u start ys t)
    (shape : Shape c slot v u expr g) {k : Key}
    (other : ∀ p ∈ ys, k ≠ .field slot p.1) : t k = start k := by
  induction history with
  | nil => rfl
  | @write s t ys sender y _ _ _ _ _ step _ ih =>
    rw [update_frame shape step (other (sender,y) (by simp))]
    exact ih fun p mem => other p (List.mem_append_left _ mem)

theorem stream_snoc (who sender y : Nat) (ys : List (Nat × Nat)) :
    stream who (ys ++ [(sender,y)]) =
      stream who ys ++ if sender = who then [y] else [] := by
  by_cases eq : sender = who <;> simp [stream,eq]

/-- An arbitrary interleaving on the whole store reduces to independent
    one-dimensional folds. Undefined arithmetic cannot enter any fold. -/
theorem Committed.fold (history : Committed c u start ys t)
    (shape : Shape c slot v u expr g) (who : Nat) :
    (stream who ys).foldl (Cell.accumulate expr) (some (start (.field slot who))) =
      some (t (.field slot who)) := by
  induction history with
  | nil => rfl
  | @write s t ys sender y n static out _ input step ok ih =>
    obtain ⟨_,eq,_,value,rfl⟩ := shape.effect step ok
    cases eq
    rw [stream_snoc,List.foldl_append,ih]
    by_cases same : sender = who
    · subst sender
      simp [Cell.accumulate,value,put]
    · simp [same,put,Ne.symm same]

theorem Committed.agree {other : State} {zs : List (Nat × Nat)}
    (history : Committed c u start ys t) (alt : Committed c u s zs other)
    (shape : Shape c slot v u expr g) (who : Nat)
    (initial : start (.field slot who) = s (.field slot who))
    (same : stream who ys = stream who zs) :
    t (.field slot who) = other (.field slot who) := by
  have h := history.fold shape who
  rw [initial,same,alt.fold shape who] at h
  exact (Option.some.inj h).symm

/-- Different owners' calls may be reordered arbitrarily. This preserves
    the entire resulting state, including all keys outside the entity. -/
theorem Committed.independent {other : State} {zs : List (Nat × Nat)}
    (history : Committed c u start ys t) (alt : Committed c u start zs other)
    (shape : Shape c slot v u expr g) (same : ∀ who, stream who ys = stream who zs) :
    t = other := by
  funext k
  by_cases owned : ∃ who, k = .field slot who
  · obtain ⟨who,rfl⟩ := owned
    exact history.agree alt shape who rfl (same who)
  · exact (history.frame shape fun p _ => fun e => owned ⟨p.1,e⟩).trans
      (alt.frame shape fun p _ => fun e => owned ⟨p.1,e⟩).symm

end FormalEVM.DSL.Account
