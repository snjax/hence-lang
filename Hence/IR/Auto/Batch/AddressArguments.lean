import Hence.DSL.Fixed.Requests

/-! Bound the addresses that a Fixed client passes to its peers. Inspect
    the ABI layout, including address arrays. The target is checked independently
    by Routes. A numeric return cannot become an address silently. -/
namespace Hence.DSL.Fixed

/-- Malformed lists fail even when the unmatched argument isn't an address. -/
def scopeArgs (sender self : Nat) : List Atom → List Nat → Prop
  | [], [] => True
  | .address :: ts, a :: xs => (a = sender ∨ a = self) ∧ scopeArgs sender self ts xs
  | _ :: ts, _ :: xs => scopeArgs sender self ts xs
  | _, _ => False

def localArguments (c : Context) (r : Request) := scopeArgs c.sender c.self r.method.layout r.args

def UsesLocal {σ : Type} (d : Endpoint σ) :=
  ∀ s c xs, (d.admit s c xs).Requests (localArguments c)

variable {σ : Type}
/-- Quantify over the input context, state, all possible user arguments and
    replies, including unreachable continuations and replies to failing calls. -/
def LocalArguments (ds : List (Endpoint σ)) := ∀ d ∈ ds, UsesLocal d
theorem LocalArguments.nil : LocalArguments ([] : List (Endpoint σ)) := by simp [LocalArguments]
theorem LocalArguments.cons {d : Endpoint σ} {ds : List (Endpoint σ)}
    (head : UsesLocal d) (tail : LocalArguments ds) : LocalArguments (d :: ds) :=
  fun _ h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ head) (tail _)

theorem UsesLocal.action {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, Inputs (Flow.Requests (localArguments c)) ts (f s c)) :
    UsesLocal (action name ts f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact (safe s c).applied valid
  · trivial

theorem UsesLocal.ackAction {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, Inputs (Flow.Requests (localArguments c)) ts (f s c)) :
    UsesLocal (ackAction name ts f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.Requests.bind ((safe s c).applied valid)
    intro result
    trivial
  · trivial

theorem UsesLocal.query {name : String} {ts : List Field} {out : Atom}
    {f : σ → Context → Args ts (Flow Nat)}
    (safe : ∀ s c, Inputs (Flow.Requests (localArguments c)) ts (f s c)) :
    UsesLocal (query name ts out f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid =>
    apply Flow.Requests.bind ((safe s c).applied valid)
    intro value
    unfold require
    split <;> trivial
  · trivial

macro "verify_local_args " table:ident " with " "[" defs:ident,* "]" : tactic =>
  `(tactic| (
    unfold $table:ident
    repeat' with_reducible apply LocalArguments.cons
    all_goals first
      | exact LocalArguments.nil
      | (first | refine UsesLocal.query ?_ | refine UsesLocal.action ?_ | refine UsesLocal.ackAction ?_
         intro s c
         check_requests_using [$[$defs:ident],*] with
           (solve | repeat' first
             | exact True.intro
             | exact Or.inl rfl
             | exact Or.inr rfl
             | refine And.intro ?_ ?_))))

end Hence.DSL.Fixed
