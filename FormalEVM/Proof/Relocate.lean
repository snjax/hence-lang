import FormalEVM.Proof.Library
namespace FormalEVM.Proof.Inline
open EVM
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def portable (q : Bytes) (k : Nat) : Prop :=
  let op := (q[k]?.getD 0).toNat
  op ≠ 0x38 ∧ op ≠ 0x39 ∧ op ≠ 0x56 ∧ op ≠ 0x57 ∧ op ≠ 0x58

def offset (n : Nat) : Action → Action
  | .next g f => .next g {f with pc := n + f.pc}
  | a => a

theorem move (p q : Bytes) (k : Nat) (s : List Nat) (m : Bytes) (i : Input)
    (safe : portable q k) :
    step (p ++ q) i ⟨p.length+k,s,m⟩ = offset p.length (step q i ⟨k,s,m⟩) := by
  unfold portable at safe
  dsimp only [step]
  rw [fetch,shift]
  split <;> try rfl
  all_goals try contradiction
  all_goals try (exfalso; exact safe.1 (by assumption))
  all_goals try (exfalso; exact safe.2.1 (by assumption))
  all_goals try (exfalso; exact safe.2.2.1 (by assumption))
  all_goals try (exfalso; exact safe.2.2.2.1 (by assumption))
  all_goals try (exfalso; exact safe.2.2.2.2 (by assumption))
  all_goals split <;> simp only [offset, Nat.add_assoc]
  all_goals split <;> try rfl
  all_goals split <;> try rfl
  all_goals split <;> try rfl

/-- A checked instruction inside any enclosing byte string. The suffix is
    part of the instruction premise, so a truncated PUSH cannot be used. -/
theorem tick {p q : Bytes} {i : Input} {k toPC fee cost : Nat}
    {s next : List Nat} {mem : Bytes} {dest : Frame}
    (safe : portable q k)
    (effect : step q i ⟨k,s,mem⟩ = .next fee ⟨toPC,next,mem⟩)
    (bounds : 0 < fee ∧ fee ≤ cost ∧ next.length ≤ 1024)
    (tail : Path (p ++ q) i ⟨p.length+toPC,next,mem⟩ (cost-fee) dest) :
    Path (p ++ q) i ⟨p.length+k,s,mem⟩ cost dest := by
  refine Path.first ?_ bounds tail
  rw [move p q k s mem i safe,effect]
  rfl

end FormalEVM.Proof.Inline
