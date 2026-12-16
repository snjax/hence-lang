import FormalEVM.EVM.Path

namespace FormalEVM.EVM
set_option maxHeartbeats 2000000

/-- Expose extra stack words below the operands of a certified fragment. -/
def Frame.withTail (a : Frame) (tail : List Nat) : Frame := {a with stack := a.stack ++ tail}

variable {c : Bytes} {i : Input} {a b : Frame} {g : Nat}

/-- Any continuing pure instruction preserves lower stack words and can
    grow the stack by at most one word per two gas. Handle this only under
    a positive step witness, since underflow can disappear on a larger stack. -/
theorem step_tail (h : step c i a = .next g b) (tail : List Nat) :
    step c i (a.withTail tail) = .next g (b.withTail tail) ∧
    b.stack.length ≤ a.stack.length + g/2 := by
  unfold Frame.withTail step at *
  dsimp only at h ⊢
  generalize (c[a.pc]?.getD 0).toNat = op at h ⊢
  generalize a.stack = s at h ⊢
  split at h
  all_goals try contradiction
  all_goals try (cases h; constructor; rfl; simp only [List.length_cons]; omega)
  · split at h
    · cases h
      constructor
      · simp only [List.cons_append,ite_eq_left (by assumption)]
      · simp; omega
    · contradiction
  · split at h
    · cases h
      constructor
      · simp only [List.cons_append,ite_eq_left (by assumption)]
      · simp; omega
    · split at h
      · cases h
        constructor
        · simp only [List.cons_append,ite_eq_right (by assumption),ite_eq_left (by assumption)]
        · simp; omega
      · contradiction
  · have range : 96 ≤ op ∧ op ≤ 159 := by
      apply Classical.byContradiction
      intro bad
      have w : ¬ 0 < width op := by unfold width; split <;> omega
      rw [ite_eq_right w,ite_eq_right (by omega),ite_eq_right (by omega)] at h
      split at h <;> contradiction
    · split <;> try omega
      split at h
      · cases h
        rw [ite_eq_left (by assumption)]
        exact ⟨rfl,by simp⟩
      next w =>
        rw [ite_eq_right w]
        split at h
        next dup =>
          rw [ite_eq_left dup]
          split at h
          next x get =>
            cases h
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get]
            exact ⟨rfl,by simp⟩
          · contradiction
        next nd =>
          rw [ite_eq_right nd]
          split at h
          next swap =>
            rw [ite_eq_left swap]
            split at h
            next x rest y get =>
              cases h
              have idx := (List.getElem?_eq_some_iff.mp get).choose
              rw [List.getElem?_append_left idx,get]
              refine ⟨?_,by simp⟩
              simp only [List.cons_append]
              rw [← List.cons_append,List.set_append_left 0 _ (by simp),
                List.set_append_left _ _ (by simpa only [List.length_set] using idx)]
            · contradiction
          · split at h <;> contradiction


namespace Path

/-- A path with an explicit bound on each intermediate stack. The initial
    stack is checked by the preceding instruction, as for Path itself. -/
inductive Below (cap : Nat) (code : Bytes) (input : Input) : Frame → Nat → Frame → Prop
  | refl (a : Frame) : Below cap code input a 0 a
  | cons {a b d : Frame} {cost paid : Nat}
      (h : step code input a = .next cost b)
      (limit : 0 < cost ∧ b.stack.length ≤ cap)
      (tail : Below cap code input b paid d) : Below cap code input a (cost+paid) d

variable {cap cost extra : Nat} {d : Frame}

theorem Below.first (h : step c i a = .next g b)
    (limit : 0 < g ∧ g ≤ cost ∧ b.stack.length ≤ cap)
    (tail : Below cap c i b (cost-g) d) : Below cap c i a cost d := by
  have p := Below.cons h ⟨limit.1,limit.2.2⟩ tail
  rwa [Nat.add_sub_of_le limit.2.1] at p

theorem Below.trans (p : Below cap c i a cost b) (q : Below cap c i b extra d) :
    Below cap c i a (cost+extra) d := by
  induction p with
  | refl => simpa using q
  | cons h l _ ih => rw [Nat.add_assoc]; exact .cons h l (ih q)

theorem Below.append (p : Below cap c i a cost b) (tail : List Nat)
    (room : tail.length + cap ≤ 1024) :
    Path c i (a.withTail tail) cost (b.withTail tail) := by
  induction p with
  | refl => exact .refl _
  | cons h l _ ih =>
    refine .cons (step_tail h tail).1 ⟨l.1,?_⟩ ih
    simp only [Frame.withTail,List.length_append]
    omega

theorem Below.path (p : Below cap c i a cost b) (fit : cap ≤ 1024) :
    Path c i a cost b := by
  simpa [Frame.withTail] using p.append [] (by simpa)

/-- Any pre-existing pure path can be lifted using its cost alone. -/
theorem bounded (p : Path c i a cost b) (room : a.stack.length + cost/2 ≤ cap) :
    Below cap c i a cost b := by
  induction p with
  | refl => exact .refl _
  | cons h l _ ih =>
    have growth := (step_tail h []).2
    exact .cons h ⟨l.1,by omega⟩ (ih (by omega))

theorem append (p : Path c i a cost b) (tail : List Nat)
    (room : tail.length + a.stack.length + cost/2 ≤ 1024) :
    Path c i (a.withTail tail) cost (b.withTail tail) :=
  (p.bounded (Nat.le_refl _)).append tail (by omega)

end Path
end FormalEVM.EVM
