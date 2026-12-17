import FormalEVM.DSL.Fixed.Read

/-! Conditional properties of a Fixed API. Only a successful, single-word
view reply may be constrained. The filter is a proof device, independent
of the executable endpoint and of the caller's storage. -/
namespace FormalEVM.DSL.Fixed.Assumed

variable {α β σ : Type} {law : Request → Nat → Prop} {P : σ → Prop}
    {d : Endpoint σ} {ds : List (Endpoint σ)}

def Allows (law : Request → Nat → Prop) (req : Request) : Reply → Prop
  | .returned [x] => req.method.view = true → law req x
  | _ => True

open scoped Classical in
noncomputable def restrict (law : Request → Nat → Prop) : Flow α → Flow α
  | .call req k => .call req fun reply =>
      if Allows law req reply then restrict law (k reply) else .fail
  | .done x => .done x
  | .reason msg => .reason msg
  | .fail => .fail

def All (law : Request → Nat → Prop) (Q : α → Prop) (flow : Flow α) : Prop :=
  Flow.All Q (restrict law flow)

theorem restrict_bind (law : Request → Nat → Prop) (m : Flow α) (k : α → Flow β) :
    restrict law (m >>= k) = (restrict law m >>= fun x => restrict law (k x)) := by
  induction m with
  | call req k ih =>
    simp only [Bind.bind,Flow.bind,restrict]
    congr 1
    funext r
    split <;> first | exact ih r | rfl
  | _ => rfl

theorem restrict_pure (law : Request → Nat → Prop) (x : α) :
    restrict law (pure x) = pure x := rfl

theorem restrict_lift (law : Request → Nat → Prop) (x : Option α) :
    restrict law (liftM x) = liftM x := by cases x <;> rfl

theorem restrict_ite (law : Request → Nat → Prop) (p : Prop) [Decidable p] (a b : Flow α) :
    restrict law (if p then a else b) = if p then restrict law a else restrict law b := by
  split <;> rfl

theorem restrict_require (law : Request → Nat → Prop) (p : Prop) [Decidable p] :
    restrict law (require p) = require p := by unfold require; split <;> rfl

theorem restrict_insist (law : Request → Nat → Prop) (p : Prop) [Decidable p] (msg : String) :
    restrict law (insist p msg) = insist p msg := by unfold insist; split <;> rfl

theorem restrict_requireOr (law : Request → Nat → Prop) (p : Prop) [Decidable p]
    (decl : ErrorDecl) (values : List Nat) :
    restrict law (requireOr p decl values) = requireOr p decl values :=
  requireOr_cases (P := fun h => restrict law h = h) (fun _ => rfl) rfl (fun _ => rfl)

/-- Restriction cannot create new successful transcripts. -/
theorem success {m : Flow α} {tr : Transcript} {x : α}
    (ok : (restrict law m).replay tr = some (.success x)) : m.replay tr = some (.success x) := by
  induction m generalizing tr with
  | call req k ih =>
    rw [restrict] at ok
    obtain ⟨reply,tail,rfl,h⟩ := Flow.required ok
    split at h
    · simp [Flow.replay, ih reply h]
    · cases tail <;> simp [Flow.replay] at h
  | _ => exact ok

theorem All.ofAll {Q : α → Prop} {m : Flow α} (h : Flow.All Q m) : All law Q m := by
  unfold All
  induction m with
  | call req k ih =>
    rw [restrict]
    intro reply
    dsimp only
    split
    · exact ih reply (h reply)
    · exact Flow.All.fail
  | _ => exact h

def getter (target : Nat) (method : String) (args : List Nat)
    (fields : List Field := args.map (fun _ => .scalar .address)) : Request :=
  ⟨target,⟨method,fields,[.scalar .uint],true⟩,args⟩

theorem readWordBound {target : Nat} {method : String} {args : List Nat}
    {fields : List Field} :
    Flow.All (fun x => InWord x ∧ law (getter target method args fields) x)
      (restrict law (readWord target method args fields)) := by
  unfold readWord
  rw [restrict]
  rintro (_ | _ | _ | ⟨x, _ | _⟩)
  all_goals dsimp only
  all_goals first
    | (split <;> exact Flow.All.fail)
    | (split
       next ok =>
         split
         · exact ⟨by assumption,ok rfl⟩
         · exact Flow.All.fail
       next => exact Flow.All.fail)

def Maintains (law : Request → Nat → Prop) (P : σ → Prop) (d : Endpoint σ) : Prop :=
  ∀ s c xs, P s → c.Canonical → All law (fun r => P r.state) (d.admit s c xs)

def Preserves (law : Request → Nat → Prop) (P : σ → Prop) (ds : List (Endpoint σ)) : Prop :=
  ∀ d ∈ ds, Maintains law P d

theorem Maintains.query {name : String} {ts : List Field} {out : Atom}
    {f : σ → Context → Args ts (Flow Nat)} : Maintains law P (query name ts out f) :=
  fun s c xs pre _ => All.ofAll (Fixed.Preserves.query s c xs pre)

theorem Maintains.action {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, P s → c.Canonical → Inputs (All law (fun r => P r.state)) ts (f s c)) :
    Maintains law P (action name ts f) := by
  intro s c xs init env
  unfold Endpoint.admit
  split
  next valid => exact (safe s c init env).applied valid
  · trivial

theorem Preserves.nil : Preserves law P [] := by simp [Preserves]

theorem Preserves.cons (head : Maintains law P d) (tail : Preserves law P ds) :
    Preserves law P (d :: ds) := by
  intro e mem
  rcases List.mem_cons.mp mem with eq | h
  · exact eq.symm ▸ head
  · exact tail e h

end FormalEVM.DSL.Fixed.Assumed
