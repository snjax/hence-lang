import Hence.Core.Exec.Frames
import Hence.Core.Sound.Family

/-! What a caller may use about the answers of the contracts that it calls.

`Says` is what is known about an answer. For an assumed endpoint it is the law
that the source states, for a certified one it is proved from the package of
the callee. A path of the code follows the flow of the specification, so the
facts are collected along the same flow. -/
namespace Hence.Core
open EVM World World.Execution
open World.Calls hiding data

/-- What is known about the answer to a request. -/
abbrev Says := Spec.Request → Spec.Reply → Prop

/-- Nothing is known. This is the present meaning of a call. -/
def Says.nothing : Says := fun _ _ => True

/-- What the packages of `cs` prove about certified endpoints, by the name in the source. -/
def Says.certified (cs : List Child) : Says
  | .call _ _ sig args (.certified n), .returned vs => ∃ D ∈ cs, D.name = n ∧ D.package.spec.Answers sig.canonical args vs
  | _, _ => True

/-- Along the flow, each of these calls got an answer of which `says` is true. -/
inductive Package.Honest (P : Package) (says : Says) : Spec.Flow → List Talk → Prop
  | nil (f : Spec.Flow) : Honest P says f []
  | call {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} {v : Talk} {vs : List Talk}
      (here : P.Sends v q → says q (v.reply q)) (rest : P.Sends v q → ∀ s, Honest P says (k s (v.reply q)) vs) :
      Honest P says (.call q none k) (v :: vs)
  | over {f : Spec.Flow} {v : Talk} {vs : List Talk} (ends : ∀ q k, f ≠ .call q none k) : Honest P says f (v :: vs)

namespace Exec

/-- The same for the answers as the code sees them. -/
def Kept (says : Says) : Spec.Flow → List Heard → Prop
  | .call q none k, x :: xs => Abi.sent q = some x.asks → says q (x.reply q) ∧ ∀ s, Kept says (k s (x.reply q)) xs
  | _, _ => True

variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {me : Address} {φ : Phase} {σ : Val} {xs : List Sent}
  {vs : List Talk} {says : Says}

omit H in
theorem Kept.nil (f : Spec.Flow) : Kept says f [] := by
  cases f with
  | call q w k => cases w <;> trivial
  | done | fail | stuck => trivial

/-- What is true of the calls that were made is true of the answers on the path. -/
theorem Tells.kept {f : Spec.Flow} (h : Tells P asked me φ σ xs vs) (honest : P.Honest says f vs) :
    Kept says f (xs.map (·.heard σ)) := by
  induction h generalizing f with
  | nil => exact .nil f
  | @cons x v xs vs head _ ih =>
    cases honest with
    | @call q k _ _ here rest =>
      intro sends
      have sent : P.Sends v q := by
        cases q with
        | call | send => exact head.asks.trans sends.symm
        | create => cases sends
      have same := head.reply q
      exact ⟨same ▸ here sent,fun s => same ▸ ih (rest sent s)⟩
    | over ends =>
      cases f with
      | call q w k => cases w with
        | none => exact absurd rfl (ends q k)
        | some => trivial
      | done | fail | stuck => trivial

omit H in
theorem Kept.nothing : ∀ {xs : List Heard} {f : Spec.Flow}, Kept .nothing f xs
  | [], f => .nil f
  | x :: xs, f => by
    cases f with
    | call q w k => cases w with
      | none => exact fun _ => ⟨trivial,fun _ => Kept.nothing⟩
      | some => trivial
    | done | fail | stuck => trivial

omit H in
/-- The fact that the prover gets for one call of a method, next to the case in which it goes on. -/
theorem Kept.answer {t v : Nat} {sig : Spec.Signature} {args : List Nat} {trust : Spec.Trust}
    {k : Spec.State → Spec.Reply → Spec.Flow} {x : Heard} {xs : List Heard}
    (h : Kept says (.call (.call t v sig args trust) none k) (x :: xs))
    (sends : Abi.sent (.call t v sig args trust) = some x.asks) {rs : List Nat}
    (reply : x.reply (.call t v sig args trust) = .returned rs) :
    says (.call t v sig args trust) (.returned rs) ∧ ∀ s, Kept says (k s (.returned rs)) xs := by
  have := h sends
  rwa [reply] at this

end Exec
end Hence.Core
