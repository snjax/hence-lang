import Hence.World.CodeLive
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
  · intro h; rw [none_.2.1] at h; cases h
  · trivial

/-- From these tables the flow may go on after the call `v`. If methods were open during it, they are the
    tables that the call left behind. Otherwise the flow does not use them. -/
def Package.Resumes (P : Package) [EVM.Hash] (asked : List EVM.Bytes) (me : World.Address) (v : Talk) :
    Option Spec.Window → Spec.State → Prop
  | none, _ => True
  | some w, s => P.At asked (Sound.account me v.after) (P.waiting {w with state := s})

/-- Along the flow, each of these calls got an answer of which `says` is true. The flow may also pass over a call that
    nobody else has seen, see `Package.Walk.skip`. Then the same holds for the calls after it. -/
inductive Package.Honest (P : Package) [EVM.Hash] (asked : List EVM.Bytes) (me : World.Address) (says : Says) :
    Spec.Flow → List Talk → Prop
  | nil (f : Spec.Flow) : Honest P asked me says f []
  | call {q : Spec.Request} {w : Option Spec.Window} {k : Spec.State → Spec.Reply → Spec.Flow} {v : Talk} {vs : List Talk}
      (here : P.Sends v q → says q (v.reply q))
      (rest : P.Sends v q → ∀ s, P.Resumes asked me v w s → Honest P asked me says (k s (v.reply q)) vs)
      (over : v.Idle → Honest P asked me says (.call q w k) vs) :
      Honest P asked me says (.call q w k) (v :: vs)
  | over {f : Spec.Flow} {v : Talk} {vs : List Talk} (ends : ∀ q w k, f ≠ .call q w k) : Honest P asked me says f (v :: vs)

section
variable [EVM.Hash] {P : Package} {asked : List EVM.Bytes} {me : World.Address}

theorem Package.Honest.always {says : Says} (true_ : ∀ q r, says q r) :
    ∀ {vs : List Talk} {f : Spec.Flow}, P.Honest asked me says f vs
  | [], f => .nil f
  | _ :: _, .call .. => .call (fun _ => true_ _ _) (fun _ _ _ => Honest.always true_) fun _ => Honest.always true_
  | _ :: _, .done _ | _ :: _, .fail _ | _ :: _, .stuck => .over nofun

theorem Package.Honest.alone {Q : Package} (none_ : Q.Unaided) {vs : List Talk} {f : Spec.Flow} :
    P.Honest asked me Q.says f vs :=
  .always (Q.says_alone none_)

theorem Package.Honest.mono {says says' : Says} (weaker : ∀ q r, says q r → says' q r) {f : Spec.Flow}
    {vs : List Talk} (h : P.Honest asked me says f vs) : P.Honest asked me says' f vs := by
  induction h with
  | nil f => exact .nil f
  | over ends => exact .over ends
  | call here _ _ ih over => exact .call (fun sends => weaker _ _ (here sends)) (fun sends s back => ih sends s back) over
end

/-- Every instruction of the ordinary machine except DELEGATECALL, which runs other code for our account. -/
def ownOpcode (n : Nat) : Bool := World.Execution.Coverage.opcode n && n != 0xf4

/-- Computed from the bytes alone: no execution reaches another instruction. The holes are data of PUSH instructions. -/
def Package.contained (P : Package) : Bool :=
  World.Execution.Coverage.sweep ownOpcode (fun i => P.holes.all fun h => i < h.start || h.start+h.bytes ≤ i) 0 0 true P.runtime

theorem Package.contained_image {P : Package} (h : P.contained = true) {code : EVM.Bytes} (img : P.Image code) :
    World.Execution.Coverage.alive ownOpcode 0 true code = true :=
  World.Execution.Coverage.sweep_alive h img.1 fun j free => img.2 j fun x m => by
    have := List.all_eq_true.mp free x m
    simp only [Nat.zero_add,Bool.or_eq_true,decide_eq_true_eq] at this
    exact this

end Hence.Core
