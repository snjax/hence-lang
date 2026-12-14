import FormalEVM.Proof.Terminal

namespace FormalEVM.EVM

/-- Segment with a checked final instruction. Useful for composing inferred
    constants with arbitrary symbolic inputs and the stateful interpreter. -/
def Returns (code : Bytes) (i : Input) (a : Frame) (b : Bill) : Prop :=
  ∃ f paid last, Path code i a paid f ∧ step code i f = .halt last b.reverted b.data ∧
    paid + last = b.cost

theorem Path.returns {code i a c b r} (p : Path code i a c b) (tail : Returns code i b r) :
    Returns code i a {r with cost := c + r.cost} := by
  obtain ⟨f, paid, last, q, h, e⟩ := tail
  exact ⟨f, c+paid, last, p.trans q, h, by simp [Nat.add_assoc,e]⟩

theorem Returns.run {code i b} (p : Returns code i {} b) (gas : Nat) :
    EVM.run code i gas = b.settle gas := by
  obtain ⟨f, paid, last, q, h, e⟩ := p
  rw [q.caller h,e]

def independent (code : Bytes) (pc : Nat) :=
  let op := (code[pc]?.getD 0).toNat
  !(op == 0x34 || op == 0x35 || op == 0x36)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem independent_step (code : Bytes) (i j : Input) (f : Frame)
    (ok : independent code f.pc = true) : step code i f = step code j f := by
  simp only [independent,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at ok
  unfold step
  dsimp only
  generalize he : (code[f.pc]?.getD 0).toNat = op at *
  split <;> first | omega | rfl

/-- Replay an input-independent suffix. Reject every attempt to read the
    environment, go out of the supported fragment or overrun the stack. -/
def constant (code : Bytes) : Nat → Nat → Frame → Option Bill
  | 0, _, _ => none
  | n+1, paid, f =>
    if independent code f.pc then
      match step code ⟨[],0⟩ f with
      | .next c g =>
        if c = 0 ∨ g.stack.length > 1024 then none else constant code n (paid+c) g
      | .halt c r data => some ⟨paid+c,r,data⟩
      | _ => none
    else none

theorem constant_sound {code : Bytes} {n paid : Nat} {f : Frame} {b : Bill}
    (h : constant code n paid f = some b) (i : Input) :
    ∃ g rest last, Path code i f rest g ∧ step code i g = .halt last b.reverted b.data ∧
      paid + rest + last = b.cost := by
  induction n generalizing f paid with
  | zero => contradiction
  | succ n ih =>
    rw [constant] at h
    split at h
    · next valid =>
        have eq := independent_step code i ⟨[],0⟩ f valid
        cases e : step code ⟨[],0⟩ f <;> rw [e] at h eq
        case next c g =>
          dsimp only at h
          split at h
          · contradiction
          obtain ⟨k,rest,last,q,halt,cost⟩ := ih h
          exact ⟨k,c+rest,last,.cons eq (by omega) q,halt,by omega⟩
        case halt c r data =>
          cases h
          exact ⟨f,0,c,.refl _,eq,rfl⟩
        all_goals contradiction
    · contradiction

theorem constant_returns {code : Bytes} {n : Nat} {f : Frame} {b : Bill}
    (h : constant code n 0 f = some b) (i : Input) : Returns code i f b := by
  simpa [Returns] using constant_sound h i

end FormalEVM.EVM
