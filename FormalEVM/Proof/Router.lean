import FormalEVM.EVM.Path
import FormalEVM.EVM.Keccak
import FormalEVM.Proof.Arithmetic
import FormalEVM.DSL.Core

namespace FormalEVM.Proof
open EVM

/-- A proposal for translating an ABI into a constant-cost dispatch table.
    'lookup' can be any mathematical function. Its output on a non-selector
    has no significance until the guard compares the complete word. -/
structure Router (M : Type) where
  method : M → DSL.Method
  lookup : Nat → Option M
  startPC : M → Nat
  bodyPC : M → Nat
  rejectPC : Nat
  entryPC : Nat
  cost : Nat
  guardCost : M → Nat

namespace Router

variable {M : Type} (r : Router M)

def Matches (m : M) (i : Input) : Prop :=
  4 + 32 * (r.method m).inputs.length ≤ i.data.length ∧
  read 4 i.data = methodID (r.method m).toSignature.canonical

instance (m : M) (i : Input) : Decidable (r.Matches m i) := by
  unfold Matches
  infer_instance

def target (s : Nat) := ((r.lookup s).map r.startPC).getD r.rejectPC

def start : Frame := ⟨r.entryPC,[],[]⟩

def fee (m : M) := r.cost + r.guardCost m

structure Checked (image : Bytes) : Prop where
  selected (m : M) : r.lookup (methodID (r.method m).toSignature.canonical) = some m
  table (i : Input) :
    Path image i r.start r.cost ⟨r.target (read 4 i.data),[read 4 i.data],[]⟩
  guard (m : M) (i : Input) :
    Path image i ⟨r.startPC m,[read 4 i.data],[]⟩ (r.guardCost m)
      ⟨if r.Matches m i then r.bodyPC m else r.rejectPC,[],[]⟩

variable {r} {image : Bytes} (c : r.Checked image) {i : Input} {m n : M}
include c

theorem Checked.located (h : r.Matches m i) : r.lookup (read 4 i.data) = some m :=
  (congrArg r.lookup h.2).trans (c.selected m)

theorem Checked.unique (a : r.Matches m i) (b : r.Matches n i) : m = n :=
  Option.some.inj ((c.located a).symm.trans (c.located b))

theorem Checked.matched (ok : r.Matches m i) :
    Path image i r.start (r.fee m) ⟨r.bodyPC m,[],[]⟩ := by
  have t := c.table i
  have g := c.guard m i
  rw [target,c.located ok] at t
  rw [ite_eq_left ok] at g
  exact t.trans g

theorem Checked.missed (bad : ∀ m, ¬r.Matches m i) :
    ∃ fee s, Path image i r.start fee ⟨r.rejectPC,s,[]⟩ ∧ s.length ≤ 1 := by
  have t := c.table i
  unfold target at t
  cases h : r.lookup (read 4 i.data) with
  | none =>
    rw [h] at t
    exact ⟨_,_,t,by simp⟩
  | some m =>
    rw [h] at t
    have g := c.guard m i
    rw [ite_eq_right (bad m)] at g
    exact ⟨_,_,t.trans g,by simp⟩

omit c in
theorem short (xs : Bytes) (h : xs.length < 4) : read 4 xs % 256 = 0 := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => simp [EVM.read,Nat.add_mod,Nat.mul_mod]
  | _::_::_::_::_ => simp at h; omega

def failure (selector size : Nat) (i : Input) :=
  let mismatch := selector ^^^ read 4 i.data
  if size = 4 then mismatch else flag (i.data.length < size) ||| mismatch

omit c in
theorem check {s len : Nat} (id : s = methodID (r.method m).toSignature.canonical)
    (size : len = 4 + 32 * (r.method m).inputs.length) (last : s % 256 ≠ 0) :
    failure s len i = 0 ↔ r.Matches m i := by
  unfold Matches failure
  rw [← id,← size]
  have min : read 4 i.data = s → 4 ≤ i.data.length := by
    intro eq
    by_cases h : i.data.length < 4
    · exact (last (eq ▸ short i.data h)).elim
    · omega
  dsimp only
  split <;> simp only [Nat.or_eq_zero_iff, xor_zero, flag_zero, Nat.not_lt] <;> grind

end Router
end FormalEVM.Proof
