import Branches

namespace FormalEVM.Bridge.Pure
open Ethereum (State UInt256)
open FormalEVM.EVM

/-- Check all possible destinations after a bit mask. This is a finite
    computation about indices rather than a search over possible selectors. -/
theorem maskCases (x mask : Nat) {P : Nat → Prop}
    (all : ∀ i : Fin (mask+1), P (i.val &&& mask)) : P (x &&& mask) := by
  have h := all ⟨x &&& mask,Nat.lt_succ_of_le Nat.and_le_right⟩
  simp only [Nat.and_assoc,Nat.and_self] at h
  exact h

theorem maskCasesLeft (x mask : Nat) {P : Nat → Prop}
    (all : ∀ i : Fin (mask+1), P (i.val &&& mask)) : P (mask &&& x) := by
  rw [Nat.and_comm]; exact maskCases x mask all

theorem jumpAt {code : Bytes} {i : Input} {pc a d : Nat} {st : List Nat} {m : Bytes}
    (target : a = d) (hit : code[pc]? = some 0x56) (valid : Destination code d)
    (height : st.length ≤ 1024)
    (taken : Complete code i ⟨d,st,m⟩) : Complete code i ⟨pc,a::st,m⟩ := by
  rw [target]; exact jump hit valid height taken


end FormalEVM.Bridge.Pure
