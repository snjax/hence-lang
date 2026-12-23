import Hence.Core.Sound.Upgrades
import Hence.Core.Sound.Family

/-! The report of an upgrade has a gas bound for every call that comes after it. This is what the number means. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

private theorem moving_mono {a b : Nat} (h : a ≤ b) : moving a ≤ moving b := by
  have w : EVM.words a ≤ EVM.words b := by unfold EVM.words; omega
  have s := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left w 2)
  unfold moving EVM.memCost
  omega

theorem passNeed_mono {a b c : Nat} (h : a ≤ b) : passNeed a c ≤ passNeed b c := by
  have := moving_mono h
  unfold passNeed; omega

theorem lateNeed_mono {a b c d : Nat} (h : a ≤ b) (k : c ≤ d) : lateNeed a c ≤ lateNeed b d := by
  have := moving_mono h
  have := moving_mono k
  unfold lateNeed; omega

/-- With `P.passed m` a call of `m` succeeds, or fails for a reason that has nothing to do with gas. -/
theorem Package.Passes.enough [Hash] {P : Package} {asked : List Bytes} {j : State} {f : Frame} {s t : Spec.State} {a : Outcome}
    {m : Spec.Method} (h : P.Passes asked j f s a t) (target : Abi.target P.spec f.data = some m)
    (named : P.spec.methods.find? (·.canonical == m.canonical) = some m) (bounded : m.outputs.all Abi.Slot.taken = true)
    (long : f.data.length ≤ 4 + Abi.size m.inputs) (paid : P.passed m ≤ f.gas) :
    a.exit.success = true ∨ 1024 ≤ j.depth ∨ (f.readOnly = true ∧ writes P.spec (Abi.input P.spec f.data) = true) ∨
      ∃ why, (P.spec.enter s (ctx j f) (Abi.input P.spec f.data)).Permits [] (.failure why) := by
  have enough := Nat.max_le.mp paid
  cases h with
  | short low =>
    have := passNeed_mono (c := (P.gas.lookup m.canonical).getD 0) long
    unfold Package.claim at low
    rw [target] at low
    dsimp only at low
    omega
  | late D says low =>
    rcases says with ⟨r,flow,rfl⟩ | ⟨why,flow,_⟩
    · exfalso
      have sized : (Abi.encode (Abi.outputs P.spec (Abi.input P.spec f.data)) r.values).length ≤ Abi.size m.outputs := by
        unfold Abi.input at flow ⊢
        rw [target] at flow ⊢
        split at flow
        · next e => rw [e] at target; cases target
        next e =>
        rw [ite_eq_right e]
        dsimp only at flow ⊢
        split at flow
        · obtain ⟨g,go,rfl⟩ := flow
          cases go
        next bad =>
        rw [ite_eq_right bad]
        obtain ⟨g,go,rfl⟩ := flow
        have typed : Spec.accepts m.outputs r.values = true := (Spec.enter_typed named).after go
        unfold Abi.outputs
        dsimp only
        rw [named]
        have same := typed
        unfold Spec.accepts at same
        rw [Bool.and_eq_true,beq_iff_eq] at same
        change (Abi.encode m.outputs r.values).length ≤ _
        rw [Abi.encode_length same.1]
        exact Abi.extent_le bounded typed
      have := lateNeed_mono long sized
      omega
    · exact .inr (.inr (.inr ⟨why,flow⟩))
  | deep full => exact .inr (.inl full)
  | static ro writes => exact .inr (.inr (.inl ⟨ro,writes⟩))
  | failed why flow => exact .inr (.inr (.inr ⟨why,flow⟩))
  | done r flow exit => rw [exit]; exact .inl rfl

/-- The same for a plain payment, which reaches `receive` or is refused. -/
theorem Package.Passes.enough_bare [Hash] {P : Package} {asked : List Bytes} {j : State} {f : Frame} {s t : Spec.State} {a : Outcome}
    (h : P.Passes asked j f s a t) (plain : f.data = []) (paid : passedBare P.bare ≤ f.gas) :
    a.exit.success = true ∨ 1024 ≤ j.depth ∨ (f.readOnly = true ∧ writes P.spec (Abi.input P.spec f.data) = true) ∨
      ∃ why, (P.spec.enter s (ctx j f) (Abi.input P.spec f.data)).Permits [] (.failure why) := by
  have enough := Nat.max_le.mp paid
  cases h with
  | short low =>
    rw [plain] at low
    have : P.claim [] = P.bare := rfl
    rw [this] at low
    exact absurd enough.1 (Nat.not_le_of_lt low)
  | late D says low =>
    rcases says with ⟨r,flow,rfl⟩ | ⟨why,flow,_⟩
    · rw [plain] at low
      exact absurd enough.2 (Nat.not_le_of_lt low)
    · exact .inr (.inr (.inr ⟨why,flow⟩))
  | deep full => exact .inr (.inl full)
  | static ro writes => exact .inr (.inr (.inl ⟨ro,writes⟩))
  | failed why flow => exact .inr (.inr (.inr ⟨why,flow⟩))
  | done r flow exit => rw [exit]; exact .inl rfl

end Hence.Core
