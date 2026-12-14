import FormalEVM.World.Dependency
import FormalEVM.DSL.Semantics
import FormalEVM.EVM.Bytes

namespace FormalEVM.World.Wire

abbrev pack := EVM.write

theorem read_word (n : Nat) (fits : n < 256^32) (tail : Bytes) :
    EVM.read 32 (pack 32 n ++ tail) = n := by
  have prefix_read (front : Bytes) :
      EVM.read front.length (front ++ tail) = EVM.read front.length front := by
    induction front with
    | nil => rfl
    | cons _ _ ih => simp [EVM.read, ih]
  have first := prefix_read (pack 32 n)
  simp only [pack, EVM.write_length, EVM.read_write] at first
  exact first.trans (Nat.mod_eq_of_lt fits)

abbrev Selector := Fin (2^32)
abbrev Selectors := String → Selector

/-- The types and the argument list must agree exactly. Unit is a result only. -/
def arguments : List DSL.Ty → List Nat → Option Bytes
  | [], [] => some []
  | t :: ts, v :: vs => do
      if t != .unit && t.fits v then return pack 32 v ++ (← arguments ts vs)
      else none
  | _, _ => none

theorem arguments_layout {ts vs bs} (ok : arguments ts vs = some bs) :
    ts.length = vs.length ∧ bs.length = 32 * ts.length := by
  induction ts generalizing vs bs with
  | nil =>
    cases vs <;> simp [arguments] at ok
    subst bs; exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases h : arguments ts vs with
      | none => simp [arguments, h] at ok
      | some tail =>
        have ⟨arity, width⟩ := ih h
        simp [arguments, h] at ok
        obtain ⟨_,rfl⟩ := ok
        simp [arity, width, Nat.mul_add, Nat.add_comm, pack]

structure Outgoing where
  target : Address
  data : Bytes
  kind : Kind
  deriving Repr, DecidableEq

/-- One DSL interaction determines argument expressions, signature, target,
    mode, proof requirements and callback policy. The selector table is an
    input of the approved ABI, with its Keccak binding checked separately. -/
def request (ids : Selectors) (i : DSL.Interaction) (ctx : DSL.Context) : Option Outgoing := do
  let a ← i.target.eval ctx
  if bound : a < 2^160 then
    let values ← DSL.wireArgs ctx i.method.inputs i.args
    let payload ← arguments i.method.inputs values
    let sel := ids i.method.canonical
    let kind := if i.method.mutability == .nonpayable then Kind.call 0 else .staticCall
    return ⟨⟨a, bound⟩, pack 4 sel.val ++ payload, kind⟩
  else none

def frame (ids : Selectors) (i : DSL.Interaction) (ctx : DSL.Context)
    (p : Frame) (gas : Nat) : Option Frame := do
  let out ← request ids i ctx
  p.child out.kind out.target out.data gas

/-- Policy for one fixed-width ABI result. A complete word may have a tail.
    Unit describes a void result, for which no result bytes are consumed. -/
inductive Decoded where
  | value (n : Nat)
  | empty
  | malformed (data : Bytes)
  | reverted (data : Bytes)
  | exception
  | refused
  deriving Repr, DecidableEq

def decode (ty : DSL.Ty) : Exit → Decoded
  | .returned bs =>
      if ty = .unit then .value 0
      else if bs.isEmpty then .empty
      else if bs.length < 32 then .malformed bs
      else
        let n := EVM.read 32 bs
        if ty.fits n then .value n else .malformed bs
  | .reverted bs => .reverted bs
  | .exception => .exception
  | .refused => .refused

theorem decode_word {t : DSL.Ty} (notVoid : t ≠ .unit) {n : Nat} (good : t.fits n = true)
    (tail : Bytes) : decode t (.returned (pack 32 n ++ tail)) = .value n := by
  have fits : n < 256^32 := by
    cases t <;> simp [DSL.Ty.fits] at good notVoid ⊢ <;> omega
  have len : (pack 32 n ++ tail).length = 32 + tail.length := by simp [pack]
  have full : (pack 32 n ++ tail).isEmpty = false := by
    cases h : pack 32 n ++ tail <;> simp_all
  simp [decode, notVoid, full, len, read_word _ fits, good]

/-- A successful low-level return of false is never confused with true. -/
theorem bool_false (tail : Bytes) : decode .bool (.returned (pack 32 0 ++ tail)) = .value 0 :=
  decode_word (by decide) (by decide) _

theorem bool_true (tail : Bytes) : decode .bool (.returned (pack 32 1 ++ tail)) = .value 1 :=
  decode_word (by decide) (by decide) _

end FormalEVM.World.Wire
