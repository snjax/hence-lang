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

namespace Exec

variable [H : Hash] {P : Package} {asked : List EVM.Bytes} {me : Address} {φ : Phase} {σ : Val} {xs : List Sent}
  {vs : List Talk} {says : Says}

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
