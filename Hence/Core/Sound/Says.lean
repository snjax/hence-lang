import Hence.World.CodeCoverage
import Hence.Core.Sound.Calls
import Hence.Core.Spec.Assume

/-! What a contract knows about the answers of the contracts that it calls. -/
namespace Hence.Core

namespace Abi

/-- Computed: an answer with these types can be read back without loss. -/
def plain (outs : List Spec.Slot) : Bool :=
  outs.all Slot.static && (Spec.flat outs).all fun s => fits s.wire

/-- The same types on the wire. Names do not matter, and a caller may take a truth value for an
    acknowledgement. -/
def Slot.like (mine theirs : Spec.Slot) : Bool :=
  mine.ty == theirs.ty && mine.count == theirs.count &&
    (mine.wire == theirs.wire || mine.wire == .ack && theirs.wire == .bool)

def alike : List Spec.Slot → List Spec.Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => Slot.like a b && alike as bs
  | _, _ => false

/-- Computed: this contract has the method that an interface describes. -/
def offers (p : Core.Spec) (sig : Spec.Signature) : Bool :=
  p.methods.any fun m => m.canonical == sig.canonical && m.view == sig.view && alike sig.inputs m.inputs &&
    alike sig.outputs m.outputs && plain m.inputs && plain m.outputs

end Abi

/-- What is known about the answer to a request. -/
abbrev Says := Spec.Request → Spec.Reply → Prop

/-- An answer of a certified endpoint is one that the specification of the callee gives, if the
    callee offers this method and the arguments fit it. An answer of an assumed endpoint obeys the
    law that the source states. Nothing is known about other endpoints, and nothing if the package
    does not name the callee or the assumption. -/
def Package.says (P : Package) : Says
  | .call _ _ sig args (.certified n), .returned vs => ∀ p, P.peers.lookup n = some p → Abi.offers p sig = true →
      Spec.accepts sig.inputs args = true → p.Answers sig.canonical args vs
  | .call _ _ _ args (.assumed n law), .returned vs => n ∈ P.laws → Spec.lawful law args vs = true
  | _, _ => True

/-- Without certified callees and assumptions nothing is claimed. -/
theorem Package.says_alone {P : Package} (none_ : P.Unaided) (q : Spec.Request) (r : Spec.Reply) : P.says q r := by
  unfold Package.says
  split
  · intro p h; rw [none_.1] at h; cases h
  · intro h; rw [none_.2] at h; cases h
  · trivial

/-- Along the flow, each of these calls got an answer of which `says` is true. -/
inductive Package.Honest (P : Package) (says : Says) : Spec.Flow → List Talk → Prop
  | nil (f : Spec.Flow) : Honest P says f []
  | call {q : Spec.Request} {k : Spec.State → Spec.Reply → Spec.Flow} {v : Talk} {vs : List Talk}
      (here : P.Sends v q → says q (v.reply q)) (rest : P.Sends v q → ∀ s, Honest P says (k s (v.reply q)) vs) :
      Honest P says (.call q none k) (v :: vs)
  | over {f : Spec.Flow} {v : Talk} {vs : List Talk} (ends : ∀ q k, f ≠ .call q none k) : Honest P says f (v :: vs)

theorem Package.Honest.always {P : Package} {says : Says} (true_ : ∀ q r, says q r) :
    ∀ {vs : List Talk} {f : Spec.Flow}, P.Honest says f vs
  | [], f => .nil f
  | v :: vs, f => by
    by_cases h : ∃ q k, f = .call q none k
    · obtain ⟨q,k,rfl⟩ := h
      exact .call (fun _ => true_ q _) fun _ _ => Honest.always true_
    · exact .over fun q k e => h ⟨q,k,e⟩

theorem Package.Honest.alone {P Q : Package} (none_ : Q.Unaided) {vs : List Talk} {f : Spec.Flow} : P.Honest Q.says f vs :=
  .always (Q.says_alone none_)

theorem Package.Honest.mono {P : Package} {says says' : Says} (weaker : ∀ q r, says q r → says' q r) {f : Spec.Flow}
    {vs : List Talk} (h : P.Honest says f vs) : P.Honest says' f vs := by
  induction h with
  | nil f => exact .nil f
  | over ends => exact .over ends
  | call here _ ih => exact .call (fun sends => weaker _ _ (here sends)) fun sends s => ih sends s

/-- Every instruction of the ordinary machine except DELEGATECALL, which runs other code for our account. -/
def ownOpcode (n : Nat) : Bool := World.Execution.Coverage.opcode n && n != 0xf4

/-- Computed from the bytes alone. -/
def Package.contained (P : Package) : Bool := World.Execution.Coverage.scan ownOpcode 0 P.runtime

end Hence.Core
