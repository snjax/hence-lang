import FormalEVM.DSL.Fixed.Protocol

namespace FormalEVM.DSL.Fixed

abbrev Transcript := List (Request × Reply)

inductive Answer (α : Type) where
  | success (value : α)
  | revert (reason : Option Reason)
  | staticViolation

/-- A missing, reordered, changed or unused call invalidates the evidence.
    Reverting matters even if the external calls' effects are rolled back. -/
def Flow.replay {α : Type} (flow : Flow α) : Transcript → Option (Answer α)
  | [] =>
    match flow with
    | .done a => some (.success a)
    | .fail => some (.revert none)
    | .reason msg => some (.revert (some msg))
    | .call .. => none
  | (actual,reply) :: rest =>
    match flow with
    | .call expected k =>
      if actual = expected then (k reply).replay rest else none
    | _ => none

variable {σ : Type}

def Endpoint.run (d : Endpoint σ) (s : σ) (c : Context) (xs : List Nat)
    (locked static : Bool) (calls : Transcript) : Option (Answer (Result σ)) :=
  if locked || !d.header.accepts xs then Flow.fail.replay calls
  else if static && !d.header.view then
    if calls.isEmpty then some .staticViolation else none
  else (d.body s c xs).replay calls

theorem Endpoint.locked (d : Endpoint σ) (s : σ) (c : Context) (xs : List Nat)
    (static : Bool) (calls : Transcript) :
    d.run s c xs true static calls =
    if calls.isEmpty then some (.revert none) else none := by
  cases calls <;> rfl

theorem Endpoint.malformed (d : Endpoint σ) (s : σ) (c : Context) (xs : List Nat)
    (bad : d.header.accepts xs = false) (locked static : Bool) (calls : Transcript) :
    d.run s c xs locked static calls =
    if calls.isEmpty then some (.revert none) else none := by
  cases calls <;> simp [run,bad,Flow.replay]

theorem Flow.noExtras {α : Type} (a : α) (e : Request × Reply) (rest : Transcript) :
    (Flow.done a).replay (e :: rest) = none := rfl

theorem Flow.required {α : Type} {req : Request} {k : Reply → Flow α}
    {steps : Transcript} {out : Answer α}
    (h : (Flow.call req k).replay steps = some out) :
    ∃ reply tail, steps = (req,reply) :: tail ∧ (k reply).replay tail = some out := by
  cases steps with
  | nil => simp [replay] at h
  | cons p rest =>
    rcases p with ⟨actual,reply⟩
    simp only [replay] at h
    split at h
    · subst actual
      exact ⟨reply,rest,rfl,h⟩
    · contradiction

end FormalEVM.DSL.Fixed
