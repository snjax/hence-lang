import Hence.EVM.Storage

/-! Opcode coverage and successors for the single-address interpreter.
    The property applies even at PCs not reached in a particular execution.
    A short stack or an invalid jump may fault, but cannot require a host
    extension. PUSH data follows the EVM padding convention. -/
namespace Hence.EVM

private def pureOpcode (op : Nat) : Bool :=
  fixedOpcode op || decide (0 < width op ∨ 0x80 ≤ op ∧ op ≤ 0x8f ∨ 0x90 ≤ op ∧ op ≤ 0x9f)

private def storageOpcode (op : Nat) : Bool :=
  decide (op = 0x20 ∨ op = 0x33 ∨ op = 0x54 ∨ op = 0x55 ∨ 0xa0 ≤ op ∧ op ≤ 0xa4)

/-- Covered by `Storage.step`, without any world or call extension. -/
def supported (op : Nat) : Bool := pureOpcode op || storageOpcode op

private def PureStep (code : Bytes) (f : Frame) (op : Nat) : Action → Prop
  | .next _ b => b.pc = f.pc + 1 + width op ∨ b.pc ∈ jumpdests code
  | .unsupported => pureOpcode op = false
  | _ => True

private def ExtraStep (f : Frame) (op : Nat) : Storage.Action → Prop
  | .next _ _ b _ => b.pc = f.pc + 1 + width op
  | .unsupported => storageOpcode op = false
  | _ => True

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private theorem pureStep (code : Bytes) (i : Input) (f : Frame) :
    PureStep code f ((code[f.pc]?.getD 0).toNat) (step code i f) := by
  unfold step
  dsimp only
  generalize (code[f.pc]?.getD 0).toNat = op
  split <;> first | exact True.intro | exact Or.inl rfl | skip
  all_goals repeat' first
    | exact True.intro
    | exact Or.inl rfl
    | exact Or.inr (by assumption)
    | split
  all_goals first
    | exact Or.inl (congrArg (f.pc + 1 + ·) (Nat.eq_zero_of_not_pos (by assumption)).symm)
    | simp only [PureStep,pureOpcode,Bool.or_eq_false_iff,decide_eq_false_iff_not]
      exact ⟨Bool.eq_false_iff.mpr (by assumption),
        fun h => by rcases h with h | h | h <;> contradiction⟩

private theorem extraStep [H : Hash] (op : Nat) (e : Storage.Env) (f : Frame) (s : Storage.State) :
    ExtraStep f op (Storage.extra op e f s) := by
  unfold Storage.extra
  dsimp only
  split <;> first | exact True.intro | rfl | skip
  all_goals repeat' first | exact True.intro | rfl | split
  all_goals simp only [ExtraStep,storageOpcode,decide_eq_false_iff_not,width] <;> grind only

variable {code : Bytes} {i : Input} {e : Storage.Env} {f b : Frame} {s t : Storage.State}
  {cost guard : Nat} [H : Hash]

theorem supported_step (h : supported ((code[f.pc]?.getD 0).toNat) = true) :
    Storage.step code i e f s ≠ .unsupported := by
  have hp := pureStep code i f
  unfold Storage.step
  intro unsupported
  cases act : step code i f <;> rw [act] at unsupported <;> try contradiction
  rw [act] at hp
  have hx := extraStep (code[f.pc]?.getD 0).toNat e f s
  simp only at unsupported
  rw [unsupported] at hx
  simp only [supported,show pureOpcode _ = false from hp,show storageOpcode _ = false from hx] at h
  contradiction

theorem step_destination (move : Storage.step code i e f s = .next cost guard b t) :
    b.pc = f.pc + 1 + width ((code[f.pc]?.getD 0).toNat) ∨ b.pc ∈ jumpdests code := by
  have hp := pureStep code i f
  unfold Storage.step at move
  cases act : step code i f <;> rw [act] at move <;> try contradiction
  · cases move
    rw [act] at hp
    exact hp
  · have hx := extraStep (code[f.pc]?.getD 0).toNat e f s
    simp only at move
    rw [move] at hx
    exact Or.inl hx

end Hence.EVM
