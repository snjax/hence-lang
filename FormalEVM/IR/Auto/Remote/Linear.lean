import FormalEVM.IR.Auto.Remote.Domain
import FormalEVM.IR.Auto.Remote.Delayed

/-! Normalize checked DSL programs without substituting arithmetic expressions
for intermediate words. Every partial operation leaves exactly one bind.
This makes it possible to replay a graph one operation at a time. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open DSL.Fixed EVM

theorem liftOptionBind {α β : Type} (x : Option α) (f : α → Option β) :
    (liftM (x.bind f) : DSL.Fixed.Flow β) = DSL.Fixed.Flow.bind (liftM x) (fun y => liftM (f y)) := by
  cases x <;> rfl

theorem flowAssoc {α β γ : Type} (x : DSL.Fixed.Flow α) (f : α → DSL.Fixed.Flow β) (g : β → DSL.Fixed.Flow γ) :
    DSL.Fixed.Flow.bind (DSL.Fixed.Flow.bind x f) g = DSL.Fixed.Flow.bind x (fun y => DSL.Fixed.Flow.bind (f y) g) := by
  induction x with
  | call req resume ih => simp only [DSL.Fixed.Flow.bind, ih]
  | _ => rfl

theorem guardTrue : (guard True : Option Unit) = some () := rfl

theorem nonzeroDivision (x : Nat) {y : Nat} (h : y ≠ 0) :
    DSL.Checked.div x y = some (x/y) := by simp [DSL.Checked.div,h]

def verifyBin (x y room : Nat) (p : Option Nat) (bad : Prop) (k : Nat → Prop) :=
  x < modulus ∧ y < modulus ∧ room + 24 ≤ 1024 ∧
    (p = none → bad) ∧ ∀ z, p = some z → z < modulus → k z

theorem arithmeticStep (op : DSL.Checked.Bin) (x y : Nat) (xs : List Nat)
    (bad : Prop) (k : List Nat → Prop) :
    Arithmetic.eval op x y xs bad k ↔
    verifyBin x y xs.length (op.eval x y) bad (fun z => k (z::xs)) := Iff.rfl

macro "linearize_remote" p:ident "[" rules:ident,* "]" : tactic => `(tactic|
  (simp (config := {implicitDefEqProofs := false, maxSteps := 120000}) [admitted,
    fromWords, action, query, Header.layout, Atom.decode, Field.layout, Field.decode, Surface.message,
    applyArgs, List.range_succ, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind, -Nat.reducePow,
    Endpoint.admit, Header.accepts, DSL.Fixed.accepts, Atom.accepts, index, signed,
    replaceWord, guardTrue, nonzeroDivision, liftOptionBind, flowAssoc,
    $[$rules:ident],*] at $p:ident))

end FormalEVM.IR.Auto.FrameProof.Remote
