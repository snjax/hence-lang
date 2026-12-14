import FormalEVM.IR.Auto.Steps
import FormalEVM.IR.CompactDispatch

namespace FormalEVM.IR.Auto.Compact
open EVM Region StaticABI

/-- At the last arm comparison consumes the selector. Its XOR is zero exactly
    on a match. Combine that with the optional length failure via bitwise OR
    so the two tests need just one jump and both leave an empty stack. -/
def fused (c : Bytes) (pc bad tag n target : Nat) :=
  sees c pc [.lit 4 tag,.op 0x18] &&
    if n = 4 then
      decide (tag % 256 ≠ 0 ∧ target = pc+9) &&
        sees c (pc+6) [.lit 1 bad,.op 0x57]
    else
      decide (target = pc+14) &&
        sees c (pc+6) [.lit 1 n,.op 0x36,.op 0x10,.op 0x17,.lit 1 bad,.op 0x57]

theorem fusedWith {x : Nat} {c : Bytes} {pc bad tag n target : Nat} {i : Input}
    (ok : fused c pc bad tag n target = true) (reject : Region.reject c bad = true) :
    Path c i ⟨pc,[x],[]⟩ (if n = 4 then 19 else 30)
      ⟨if x = tag ∧ (n = 4 ∨ n ≤ i.data.length) then target else bad,[],[]⟩ := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at head
  obtain ⟨⟨a,v⟩,b,_⟩ := head
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp reject).2
  have compare : Path c i ⟨pc,[x],[]⟩ 6 ⟨pc+6,[tag ^^^ x],[]⟩ := by
    refine Path.first (Proof.Steps.push4 a v) (by simp) ?_
    refine Path.first (g := 3) (b := ⟨pc+6,[tag ^^^ x],[]⟩) ?_ (by simp) (.refl _)
    simp only [step,b]
  by_cases zero : n = 4
  · simp only [zero,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at tail
    obtain ⟨⟨nz,rfl⟩,⟨d,u⟩,j,_⟩ := tail
    have accept : tag ^^^ x = 0 ↔ x = tag ∧ (n = 4 ∨ n ≤ i.data.length) := by
      rw [Proof.xor_zero]
      simp [zero,eq_comm]
    rw [ite_eq_left zero]
    refine compare.trans (extra := 13) ?_
    refine Path.first (Proof.Steps.push1 d u) (by simp) ?_
    refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
    simp only [accept]
    exact .refl _
  simp only [zero,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at tail
  obtain ⟨rfl,⟨d,w⟩,sz,lt,o,⟨f,u⟩,j,_⟩ := tail
  let diff := tag ^^^ x
  let short := flag (i.data.length < n)
  have accept : short ||| diff = 0 ↔ x = tag ∧ (n = 4 ∨ n ≤ i.data.length) := by
    simp only [short,diff,Nat.or_eq_zero_iff,Proof.xor_zero,Proof.flag_zero,zero,false_or,
      Nat.not_lt,and_comm,eq_comm (a := tag)]
  rw [ite_eq_right zero]
  refine compare.trans (extra := 24) ?_
  refine Path.first (Proof.Steps.push1 d w) (by simp) ?_
  refine Path.first (g := 2) (b := ⟨pc+9,[i.data.length,n,diff],[]⟩) ?_ (by simp) ?_
  · simp only [step,sz]; rfl
  refine Path.first (g := 3) (b := ⟨pc+10,[short,diff],[]⟩) ?_ (by simp) ?_
  · simp only [step,lt]; rfl
  refine Path.first (g := 3) (b := ⟨pc+11,[short ||| diff],[]⟩) ?_ (by simp) ?_
  · simp only [step,o]
  refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
  simp only [accept]
  exact .refl _

theorem fusedPath {c : Bytes} {pc bad tag n target : Nat} {i : Input}
    (ok : fused c pc bad tag n target = true) (reject : Region.reject c bad = true)
    (free : i.value = 0) :
    Path c i ⟨pc,[sig i],[]⟩ (if n = 4 then 19 else 30)
      ⟨if sig i = tag ∧ allowed n i then target else bad,[],[]⟩ := by
  have h := fusedWith (x := sig i) (i := i) ok reject
  have accept : sig i = tag ∧ (n = 4 ∨ n ≤ i.data.length) ↔ sig i = tag ∧ allowed n i := by
    constructor
    · rintro ⟨hit,rfl | long⟩
      · simp only [fused,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ok
        exact ⟨hit,free,Region.Compact.fullSelector (i := i) (by rw [hit]; exact ok.2.1.1)⟩
      · exact ⟨hit,free,long⟩
    · exact fun e => ⟨e.1,.inr e.2.2⟩
  simp only [accept] at h
  exact h

end FormalEVM.IR.Auto.Compact
