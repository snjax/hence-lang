import Hence.DSL.Fixed.Sends

/-! Infer the exact call sequence from the source program. An acknowledgement is
a prediction used only to define the list. The checker independently establishes
that every successful replay has precisely these calls and acknowledgements. -/
namespace Hence.DSL.Fixed.Sends

variable {α β σ : Type}

def predicted : Flow α → List Request
  | .call req k => req :: predicted (k (.returned [1]))
  | _ => []

def inferred (d : Endpoint σ) : Spec σ :=
  fun s c xs _ => ⟨True, predicted (d.admit s c xs)⟩

/-- Mutable requests only. Reject ignored and non-canonical replies. -/
inductive Strict : Flow α → Prop where
  | fail : Strict .fail
  | reason {m} : Strict (.reason m)
  | done {x} : Strict (.done x)
  | call {req : Request} {k} (mutable : req.method.view = false)
      (stop : ∀ r, r ≠ .returned [1] → k r = .fail)
      (next : Strict (k (.returned [1]))) : Strict (.call req k)

variable {flow : Flow α}

theorem Strict.mutableRequests (h : Strict flow) :
    ∀ req ∈ predicted flow, req.method.view = false := by
  induction h with
  | call mutable _ _ ih => simpa [predicted, mutable] using ih
  | _ => simp [predicted]

theorem Strict.ordered (h : Strict flow) :
    All (fun calls _ => calls = predicted flow) flow := by
  induction h with
  | fail => exact .failed
  | reason => exact .reason
  | done => exact .done rfl
  | @call req k _ stop _ ih =>
    intro tr r ok
    obtain ⟨v,tail,rfl,next⟩ := Flow.required ok
    by_cases hv : v = .returned [1]
    · subst v
      obtain ⟨calls,rfl,eq⟩ := ih next
      exact ⟨req :: calls, rfl, by rw [predicted,eq]⟩
    · rw [stop v hv] at next
      cases tail <;> simp [Flow.replay] at next

theorem Strict.bind {k : α → Flow β} (h : Strict flow)
    (next : ∀ x, Strict (k x)) : Strict (flow >>= k) := by
  induction h with
  | fail => exact .fail
  | reason => exact .reason
  | done => exact next _
  | @call req f mutable stop _ ih =>
    apply Strict.call (k := fun r => (f r).bind k) (req := req) mutable _ ih
    intro r bad
    rw [stop r bad]
    rfl

theorem Strict.sent {req : Request} (mutable : req.method.view = false) : Strict (send req) := by
  unfold send
  refine Strict.call mutable ?_ .done
  intro r bad
  split <;> first | rfl | contradiction

theorem Strict.ret {x : α} : Strict (pure x) := .done

theorem Strict.optional {v : Option α} : Strict (liftM v : Flow α) := by
  cases v
  · exact .fail
  · exact .done

theorem Strict.guard {p : Prop} [Decidable p] : Strict (require p) := by
  unfold require
  split
  · exact .done
  · exact .fail

theorem Strict.typedGuard {p : Prop} [Decidable p] {decl : ErrorDecl} {values : List Nat} :
    Strict (requireOr p decl values) :=
  requireOr_cases (P := Strict) (fun _ => .done) .fail (fun _ => .reason)

theorem Strict.insist {p : Prop} [Decidable p] {m : String} :
    Strict (DSL.Fixed.insist p m) := by
  unfold DSL.Fixed.insist
  split
  · exact .done
  · exact .reason

theorem Strict.branch {p : Prop} [Decidable p] {a b : Flow α}
    (yes : Strict a) (no : Strict b) : Strict (if p then a else b) := by
  split <;> assumption

def Ordered (d : Endpoint σ) : Prop := ∀ s c xs, Strict (d.admit s c xs)

theorem Ordered.action {name : String} {ts : List Field}
    {f : σ → Context → Args ts (Flow (Result σ))}
    (safe : ∀ s c, Inputs Strict ts (f s c)) : Ordered (DSL.Fixed.action name ts f) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact (safe s c).applied valid
  · exact .fail

theorem Ordered.claim {ds : List (Endpoint σ)} {d : Endpoint σ}
    (h : Ordered d) (unique : ds.filter (fun e => e.header.name == d.header.name) = [d]) :
    Claim (fun _ => True) ds d.header.name (inferred d) := by
  refine ⟨d, unique, ?_⟩
  intro s c xs _ _ tr r ok
  obtain ⟨calls, trace, eq⟩ := (h s c xs).ordered ok
  exact ⟨calls, trace, True.intro, eq⟩

macro "verify_ordered_action" : tactic =>
  `(tactic| (
    refine Ordered.action ?_
    simp only [Inputs, Field.Legal, Atom.Legal, transfer, transferFrom, unchanged]
    intros
    repeat' first
      | (with_reducible refine Strict.bind ?_ (fun _ => ?_))
      | (with_reducible refine Strict.sent ?_; rfl)
      | (with_reducible exact Strict.guard)
      | (with_reducible exact Strict.insist)
      | (with_reducible exact Strict.typedGuard)
      | (with_reducible exact Strict.optional)
      | (with_reducible exact Strict.ret)
      | (with_reducible exact Strict.done)
      | (with_reducible exact Strict.fail)
      | (with_reducible exact Strict.reason)
      | (with_reducible refine Strict.branch ?_ ?_)))

end Hence.DSL.Fixed.Sends
