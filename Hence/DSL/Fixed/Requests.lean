import Hence.DSL.Fixed.Preservation

namespace Hence.DSL.Fixed

variable {α β : Type} {P Q : Request → Prop} {m : Flow α}

/-- A request policy must cover every continuation, including a continuation
selected by an unexpected or malformed reply. -/
def Flow.Requests (P : Request → Prop) : Flow α → Prop
  | .call req resume => P req ∧ ∀ reply, Flow.Requests P (resume reply)
  | .done _ | .fail | .reason _ => True

theorem Flow.Requests.bind {k : α → Flow β} (h : m.Requests P)
    (rest : ∀ x, (k x).Requests P) : (m >>= k).Requests P := by
  induction m with
  | done x => exact rest x
  | call _ _ ih => exact ⟨h.1, fun reply => ih reply (h.2 reply)⟩
  | _ => trivial

theorem Flow.Requests.weaken (h : m.Requests P)
    (each : ∀ r, P r → Q r) : m.Requests Q := by
  induction m with
  | call req _ ih => exact ⟨each req h.1, fun reply => ih reply (h.2 reply)⟩
  | _ => trivial

/-- All requests in a declared method satisfy a policy on the source state.
Rejected ABI input never enters the body. -/
def Uses {σ : Type} (policy : σ → Request → Prop) (d : Endpoint σ) : Prop :=
  ∀ s c xs, (d.admit s c xs).Requests (policy s)

def Dependencies {σ : Type} (policy : σ → Request → Prop) (ds : List (Endpoint σ)) : Prop :=
  ∀ d ∈ ds, Uses policy d

variable {σ : Type} {policy : σ → Request → Prop} {d : Endpoint σ}
    {ds : List (Endpoint σ)}

theorem Dependencies.nil : Dependencies policy [] := by simp [Dependencies]

theorem Dependencies.cons (head : Uses policy d) (tail : Dependencies policy ds) :
    Dependencies policy (d :: ds) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact head
  · exact tail e h

theorem Uses.action {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, Inputs (Flow.Requests (policy s)) ts (f s c)) :
    Uses policy (action name ts f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact (safe s c).applied valid
  · trivial

theorem Uses.ackAction {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, Inputs (Flow.Requests (policy s)) ts (f s c)) :
    Uses policy (ackAction name ts f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.Requests.bind ((safe s c).applied valid)
    intro result
    trivial
  · trivial

theorem Uses.query {name : String} {ts : List Field} {out : Atom}
    {f : σ → Context → Args ts (Flow Nat)}
    (safe : ∀ s c, Inputs (Flow.Requests (policy s)) ts (f s c)) :
    Uses policy (query name ts out f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.Requests.bind ((safe s c).applied valid)
    intro value
    unfold require
    split <;> trivial
  · trivial

namespace Flow.Requests

theorem ret {x : α} : Flow.Requests P (pure x) := trivial
theorem done {x : α} : Flow.Requests P (.done x) := trivial
theorem fail : Flow.Requests P (.fail : Flow α) := trivial
theorem reason {msg : Reason} : Flow.Requests P (.reason msg : Flow α) := trivial
theorem required {p : Prop} [Decidable p] : Flow.Requests P (require p) := by
  unfold require; split <;> trivial
theorem insisted {p : Prop} [Decidable p] {msg : String} :
    Flow.Requests P (insist p msg) := by
  unfold insist; split <;> trivial
theorem typedGuard {p : Prop} [Decidable p] {decl : ErrorDecl} {values : List Nat} :
    Flow.Requests P (requireOr p decl values) :=
  requireOr_cases (P := Flow.Requests P) (fun _ => by trivial) (by trivial) (fun _ => by trivial)
theorem optional {v : Option α} : Flow.Requests P (liftM v : Flow α) := by
  cases v <;> trivial

theorem call {req : Request} {k : Reply → Flow α} (target : P req)
    (rest : ∀ r, Flow.Requests P (k r)) : Flow.Requests P (.call req k) :=
  ⟨target,rest⟩

theorem branch {p : Prop} [Decidable p] {yes no : Flow α}
    (positive : p → yes.Requests P) (negative : ¬p → no.Requests P) :
    Flow.Requests P (if p then yes else no) := by
  split
  · exact positive ‹_›
  · exact negative ‹_›

theorem requireBind {p : Prop} [Decidable p] {k : Unit → Flow α}
    (next : p → (k ()).Requests P) : Flow.Requests P (require p >>= k) := by
  unfold require
  split
  · exact next ‹_›
  · trivial

theorem requireOrBind {p : Prop} [Decidable p] {decl : ErrorDecl} {values : List Nat}
    {k : Unit → Flow α} (next : p → (k ()).Requests P) :
    Flow.Requests P (requireOr p decl values >>= k) :=
  requireOr_cases (P := fun h => Flow.Requests P (h >>= k)) next (by trivial) (fun _ => by trivial)

theorem insistBind {p : Prop} [Decidable p] {msg : String} {k : Unit → Flow α}
    (next : p → (k ()).Requests P) : Flow.Requests P (insist p msg >>= k) := by
  unfold insist
  split
  · exact next ‹_›
  · trivial

theorem indexBind {i : Int} {n : Nat} {k : Nat → Flow α}
    (next : ∀ x, x < n → (k x).Requests P) :
    Flow.Requests P ((liftM (index i n) : Flow Nat) >>= k) := by
  cases h : index i n with
  | none => trivial
  | some x => exact next x (index_iff.mp h).2

end Flow.Requests

/-- Traverse the call graph in the DSL. Keep the conditions from require,
insist and checked ABI indices. Arbitrary option arithmetic and replies
are universally quantified, so an unknown call can never be skipped. -/
macro "check_requests_using " "[" defs:ident,* "]" " with " solveMore:tactic : tactic =>
  `(tactic| (
    simp only [Inputs, Field.Legal, Atom.Legal, $[$defs:ident],*]
    intros
    repeat' first
      | (with_reducible refine Flow.Requests.requireBind ?_; intro)
      | (with_reducible refine Flow.Requests.insistBind ?_; intro)
      | (with_reducible refine Flow.Requests.requireOrBind ?_; intro)
      | (with_reducible refine Flow.Requests.indexBind ?_; intro _ _)
      | (with_reducible refine Flow.Requests.bind ?_ (fun _ => ?_))
      | (with_reducible refine Flow.Requests.call ?_ (fun _ => ?_))
      | (with_reducible exact Flow.Requests.ret)
      | (with_reducible exact Flow.Requests.done)
      | (with_reducible exact Flow.Requests.fail)
      | (with_reducible exact Flow.Requests.reason)
      | (with_reducible exact Flow.Requests.required)
      | (with_reducible exact Flow.Requests.insisted)
      | (with_reducible exact Flow.Requests.typedGuard)
      | (with_reducible exact Flow.Requests.optional)
      | (with_reducible refine Flow.Requests.branch ?_ ?_ <;> intro)
      | split
    all_goals try simp only [$[$defs:ident],*, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, or_true, true_or, false_or]
    all_goals solve
      | assumption
      | rfl
      | exact of_decide_eq_true rfl
      | $solveMore:tactic
      | contradiction
      | (simp only [imp_false] at *; omega)
      | (split <;> first | solve | simp | omega)))

macro "check_requests " "[" defs:ident,* "]" : tactic =>
  `(tactic| check_requests_using [$[$defs:ident],*] with fail)

/-- Verify all queries and actions in a fixed-width interface. -/
macro "verify_requests " table:ident " with " "[" defs:ident,* "]" : tactic =>
  `(tactic| (
    unfold $table:ident
    repeat' with_reducible apply Dependencies.cons
    all_goals first
      | exact Dependencies.nil
      | (first | refine Uses.query ?_ | refine Uses.action ?_ | refine Uses.ackAction ?_
         intro s c
         check_requests [$[$defs:ident],*])))

end Hence.DSL.Fixed
