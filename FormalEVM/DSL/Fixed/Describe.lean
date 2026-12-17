import FormalEVM.DSL.Fixed.Dialogue
import FormalEVM.DSL.Checked

/-! Reduce a successful dialogue to an explicit list, using the same reads
for both the arithmetic guards and the actual ABI messages. The continuation
passes read witnesses under binders, so no search over possible replies is
needed. A single rewrite handles every interleaving of the primitive flows. -/
namespace FormalEVM.DSL.Fixed.Dialogue
open Lean.Parser.Tactic

variable {α β σ : Type} {Q : Transcript → α → Prop}

def Describe : Flow α → (Transcript → α → Prop) → Prop
  | .done x, post => post [] x
  | .call req k, post =>
    ∃ r, Accepts req r ∧ Describe (k r) fun t x => post ((req,r) :: t) x
  | _, _ => False

theorem Shape.describe {flow : Flow α} {tr : Transcript} {x : α} :
    Shape flow tr x ↔ Describe flow (fun t y => tr = t ∧ y = x) := by
  suffices ∀ (p : Transcript → α → Prop),
      Describe flow p ↔ ∃ t y, Shape flow t y ∧ p t y by
    simp [this]
  induction flow with
  | call q resume ih =>
    intro p
    simp only [Describe, Shape, ih]
    constructor
    · rintro ⟨r,ok,t,y,h,post⟩
      exact ⟨_,_,⟨r,t,ok,rfl,h⟩,post⟩
    · rintro ⟨_,y,⟨r,t,ok,rfl,h⟩,post⟩
      exact ⟨r,ok,t,y,h,post⟩
  | _ => simp [Describe,Shape,and_assoc]

theorem Describe.bind {m : Flow β} {f : β → Flow α} :
    Describe (m >>= f) Q ↔ Describe m fun t y => Describe (f y) fun u z => Q (t ++ u) z := by
  induction m generalizing Q with
  | call q resume ih =>
    simp only [Bind.bind, Flow.bind, Describe, List.cons_append]
    exact exists_congr fun r => and_congr_right fun _ => ih _
  | _ => simp [Bind.bind, Flow.bind, Describe]

theorem Describe.read {target name args fields} {post : Transcript → Nat → Prop} :
    Describe (readWord target name args fields) post ↔
      ∃ n, n < 2^256 ∧ post [(⟨target,⟨name,fields,[.scalar .uint],true⟩,args⟩, .returned [n])] n := by
  simp only [readWord, Describe, Accepts, ↓reduceIte]
  constructor
  · rintro ⟨_,⟨n,b,rfl⟩,h⟩
    exact ⟨n,b,by simpa [b, Describe] using h⟩
  · rintro ⟨n,b,h⟩
    exact ⟨_,⟨n,b,rfl⟩,by simpa [b, Describe] using h⟩

theorem Describe.sent {req : Request} {post : Transcript → Unit → Prop} :
    Describe (send req) post ↔ post [(req,.returned [1])] () := by
  simp only [send, Describe]
  constructor
  · rintro ⟨r,_,h⟩
    split at h <;> first | exact h | contradiction
  · intro h
    exact ⟨.returned [1],by unfold Accepts; split; exact ⟨1,by decide,rfl⟩; rfl,h⟩

theorem Describe.guard {condition : Prop} [Decidable condition] {post : Transcript → Unit → Prop} :
    Describe (require condition) post ↔ condition ∧ post [] () := by
  unfold require
  split <;> simp [Describe, *]

theorem Describe.insist {condition : Prop} [Decidable condition] {msg}
    {post : Transcript → Unit → Prop} :
    Describe (DSL.Fixed.insist condition msg) post ↔ condition ∧ post [] () := by
  unfold DSL.Fixed.insist
  split <;> simp [Describe, *]

theorem Describe.typedGuard {condition : Prop} [Decidable condition] {decl values}
    {post : Transcript → Unit → Prop} :
    Describe (requireOr condition decl values) post ↔ condition ∧ post [] () := by
  unfold requireOr
  split
  · simp [Describe, *]
  · split <;> simp [Describe, *]

theorem Describe.checked {condition : Prop} [Decidable condition] {x : α} :
    Describe (liftM (if condition then some x else none)) Q ↔ condition ∧ Q [] x := by
  split <;> simp [*] <;> first | rfl | exact id

theorem Describe.div {a b : Nat} {post : Transcript → Nat → Prop} :
    Describe (liftM (Checked.div a b)) post ↔ b ≠ 0 ∧ post [] (a / b) := by
  unfold Checked.div
  split <;> simp [*] <;> first | rfl | exact id

theorem Describe.admit {d : Endpoint σ} {s c xs} {post : Transcript → Result σ → Prop} :
    Describe (d.admit s c xs) post ↔
      d.header.accepts xs ∧ Describe (d.body s c xs) post := by
  unfold Endpoint.admit
  split <;> simp [Describe, *]

theorem Describe.branch {condition : Prop} [Decidable condition] {a b : Flow α} :
    Describe (if condition then a else b) Q ↔
      (if condition then Describe a Q else Describe b Q) := by split <;> rfl

theorem Describe.failed : Describe .fail Q ↔ False := Iff.rfl

theorem Describe.reason {msg} : Describe (.reason msg) Q ↔ False := Iff.rfl

theorem Describe.done {x : α} : Describe (.done x) Q ↔ Q [] x := Iff.rfl

theorem Describe.ret {x : α} : Describe (pure x) Q ↔ Q [] x := Iff.rfl

/-- Convert a dialogue into an existential formula over read values. Unfold
only the supplied names. The resulting conditions include ABI validation,
checked arithmetic, ordered requests, replies and the local result. -/
macro "describe_dialogue" "[" rules:ident,* "]" loc:(location)? : tactic =>
  `(tactic| (
    simp (config := {implicitDefEqProofs := false, maxSteps := 250000}) only
      [Shape.describe, ↓Describe.admit, $[$rules:ident],*, List.getElem_cons_zero,
       List.getElem_cons_succ, action, ackAction, query, applyArgs,
       Field.decode, Atom.decode, Field.layout, List.headD_cons, List.length_cons, List.length_nil,
       List.drop_succ_cons, List.drop_zero, transfer, transferFrom, unchanged,
       ↓Describe.bind, Describe.sent, Describe.read, Describe.guard, Describe.insist, Describe.typedGuard,
       Checked.add, Checked.mul, Checked.sub, Describe.checked, Describe.div, Describe.ret,
       Describe.branch, Describe.failed, Describe.reason, Describe.done,
       List.nil_append, List.cons_append] $[$loc]?))

end FormalEVM.DSL.Fixed.Dialogue
