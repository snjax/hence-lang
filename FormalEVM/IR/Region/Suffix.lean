import FormalEVM.IR.Region

namespace FormalEVM.IR.Region
open EVM

/-- Width in bytes, including PUSH immediates. -/
def span : List Insn → Nat
  | [] => 0
  | .op _ :: tail => 1 + span tail
  | .lit w _ :: tail => (1 + w) + span tail

theorem readAppend {n : Nat} {x : Bytes} (y : Bytes) (fits : n ≤ x.length) :
    read n (x ++ y) = read n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | nil => simp at fits
    | cons x xs =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at fits
      simp [EVM.read,ih fits]

/-- Constructor arguments are not assumed to be instructions. They cannot
    change any fully contained byte or PUSH immediate in the prefix. -/
theorem seesAppend {c : Bytes} {pc : Nat} {program : List Insn} (data : Bytes)
    (fits : pc + span program ≤ c.length) (ok : sees c pc program = true) :
    sees (c ++ data) pc program = true := by
  induction program generalizing pc with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | op b =>
      simp only [span] at fits
      simp only [sees, Bool.and_eq_true] at ok ⊢
      rw [List.getElem?_append_left (by omega)]
      exact ⟨ok.1,ih (by omega) ok.2⟩
    | lit w v =>
      simp only [span] at fits
      simp only [sees, Bool.and_eq_true] at ok ⊢
      rw [List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
        readAppend data (by simp only [List.length_drop]; omega)]
      exact ⟨ok.1,ih (by omega) ok.2⟩

theorem destAppend {c : Bytes} {pc : Nat} (data : Bytes) (h : pc ∈ jumpdests c) :
    pc ∈ jumpdests (c ++ data) := by
  simp only [jumpdests,List.foldl_append] at h ⊢
  generalize (List.foldl _ _ c) = start at h ⊢
  induction data generalizing start with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    obtain ⟨p,n,ds⟩ := start
    simp only at h
    by_cases skip : n = 0 <;> by_cases dest : x = 0x5b <;> simp [skip,dest,h]

theorem rejectAppend {c : Bytes} {pc : Nat} (data : Bytes)
    (fits : pc + 4 ≤ c.length) (ok : reject c pc = true) :
    reject (c ++ data) pc = true := by
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact ⟨seesAppend data fits ok.1, destAppend data ok.2⟩

end FormalEVM.IR.Region
