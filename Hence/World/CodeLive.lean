import Hence.World.CodeProgress

/-! The scan of a runtime that leaves out what no execution can reach.

After an instruction that never goes on to the next one, everything is dead up to the next JUMPDEST. Compilers keep data
there: metadata, constants and texts. A second reading takes bytes that are not known, which a constructor filled in.
They may only be the data of a PUSH. Otherwise they could change what counts as an instruction. -/
namespace Hence.World.Execution.Coverage

/-- The next instruction can only be reached by a jump. -/
def ends (n : Nat) : Bool := n == 0x00 || n == 0x56 || n == 0xf3 || n == 0xfd || n == 0xfe

/-- `k` bytes belong to the instruction before. `on` says that execution can get here without a jump. -/
def alive (allowed : Nat → Bool) : Nat → Bool → Bytes → Bool
  | _, _, [] => true
  | 0, on, b :: rest => (!(on || b == 0x5b) || allowed b.toNat) &&
      alive allowed (EVM.width b.toNat) ((on || b == 0x5b) && !ends b.toNat) rest
  | k+1, on, _ :: rest => alive allowed k on rest

/-- The same, where only the bytes at the places of `known` are known. `i` is the place of the first byte. -/
def sweep (allowed known : Nat → Bool) : Nat → Nat → Bool → Bytes → Bool
  | _, _, _, [] => true
  | i, 0, on, b :: rest => known i && (!(on || b == 0x5b) || allowed b.toNat) &&
      sweep allowed known (i+1) (EVM.width b.toNat) ((on || b == 0x5b) && !ends b.toNat) rest
  | i, k+1, on, _ :: rest => sweep allowed known (i+1) k on rest

variable {allowed known : Nat → Bool} {code : Bytes} {pc : Nat}

/-- What stands at the unknown places does not matter. -/
theorem sweep_alive : ∀ {xs ys : Bytes} {i k : Nat} {on : Bool}, sweep allowed known i k on xs = true → ys.length = xs.length →
    (∀ j, known (i+j) = true → ys[j]? = xs[j]?) → alive allowed k on ys = true
  | [], [], _, _, _, _, _, _ => by unfold alive; rfl
  | _ :: xs, y :: ys, i, k+1, on, h, size, same => by
    unfold sweep at h; unfold alive
    exact sweep_alive h (Nat.succ.inj size) fun j free => same (j+1) (by rwa [Nat.add_right_comm] at free)
  | x :: xs, y :: ys, i, 0, on, h, size, same => by
    unfold sweep at h; unfold alive
    simp only [Bool.and_eq_true] at h
    have e : y = x := Option.some.inj (same 0 h.1.1)
    rw [e,Bool.and_eq_true]
    exact ⟨h.1.2,sweep_alive h.2 (Nat.succ.inj size) fun j free => same (j+1) (by rwa [Nat.add_right_comm] at free)⟩

/-- An execution may stand here. -/
def Live (allowed : Nat → Bool) (code : Bytes) (pc : Nat) := alive allowed 0 true (code.drop pc) = true

private theorem skip (k : Nat) (on : Bool) (bs : Bytes) : alive allowed k on bs = alive allowed 0 on (bs.drop k) := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => cases bs with
    | nil => rfl
    | cons b bs => exact ih bs

theorem Live.current (h : Live allowed code pc) (zero : allowed 0 = true) : allowed (code[pc]?.getD 0).toNat = true := by
  unfold Live at h
  rw [← List.head?_drop]
  cases e : code.drop pc with
  | nil => exact zero
  | cons b bs =>
    rw [e,alive] at h
    exact (Bool.and_eq_true_iff.mp h).1

theorem Live.advance (h : Live allowed code pc) (on : ends (code[pc]?.getD 0).toNat = false) :
    Live allowed code (pc + 1 + EVM.width (code[pc]?.getD 0).toNat) := by
  unfold Live at *
  rw [← List.head?_drop] at on ⊢
  rw [← List.drop_drop,← List.drop_drop]
  cases e : code.drop pc with
  | nil => simp [alive]
  | cons b bs =>
    rw [e] at on
    rw [e,alive] at h
    have := (Bool.and_eq_true_iff.mp h).2
    rw [show ends b.toNat = false from on] at this
    exact (skip _ _ _).symm.trans this

-- The same fold as EVM.jumpdests.
private def collect (s : Nat × Nat × List Nat) (b : UInt8) :=
  let (i,k,ds) := s
  if k = 0 then (i+1,EVM.width b.toNat,if b = 0x5b then i::ds else ds)
  else (i+1,k-1,ds)

private theorem destinations (bs : Bytes) (k : Nat) (on : Bool) (ds : List Nat)
    (suffix : code.drop pc = bs) (checked : alive allowed k on bs = true) (seen : ∀ d ∈ ds, Live allowed code d) :
    ∀ d ∈ (bs.foldl collect (pc,k,ds)).2.2, Live allowed code d := by
  induction bs generalizing pc k on ds with
  | nil => exact seen
  | cons b bs ih =>
    have tail : code.drop (pc+1) = bs := by rw [← List.drop_drop,suffix]; rfl
    cases k with
    | succ k => exact ih k on ds tail checked seen
    | zero =>
      rw [alive] at checked
      apply ih _ _ _ tail (Bool.and_eq_true_iff.mp checked).2
      split
      · next e =>
        intro d mem
        rcases List.mem_cons.mp mem with rfl | old
        · unfold Live
          rw [suffix,alive]
          rw [e] at checked ⊢
          simpa using checked
        · exact seen d old
      · exact seen

theorem Live.jump (checked : alive allowed 0 true code = true) (dest : pc ∈ EVM.jumpdests code) : Live allowed code pc :=
  destinations code 0 true [] (pc := 0) (code := code) rfl checked (by simp) pc dest

private theorem local_ends {code : Bytes} {i : EVM.Input} {f : EVM.Frame} {op : Nat} (at_ : (code[f.pc]?.getD 0).toNat = op)
    (stop : ends op = true) : match EVM.step code i f with
      | .next _ b => b.pc ∈ EVM.jumpdests code
      | .unsupported => False
      | _ => True := by
  simp only [ends,Bool.or_eq_true,beq_iff_eq] at stop
  rcases stop with (((rfl | rfl) | rfl) | rfl) | rfl
  · simp [EVM.step,at_]
  · cases s : f.stack with
    | nil => simp [EVM.step,at_,s,EVM.width,EVM.further,EVM.fixedOpcode]
    | cons d s => by_cases mem : d ∈ EVM.jumpdests code <;> simp [EVM.step,at_,s,mem] <;> assumption
  · rcases s : f.stack with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> simp [EVM.step,at_,s,EVM.width,EVM.further,EVM.fixedOpcode]
  · rcases s : f.stack with _ | ⟨_,_ | ⟨_,_⟩⟩ <;> simp [EVM.step,at_,s,EVM.width,EVM.further,EVM.fixedOpcode]
  · simp [EVM.step,at_,EVM.width,EVM.further,EVM.fixedOpcode]

/-- An instruction that ends goes on only by a jump. -/
theorem jumps_on [H : EVM.Hash] {p q : Process} (move : step p = .next q) (stop : ends ((image p)[p.cpu.pc]?.getD 0).toNat = true) :
    q.cpu.pc ∈ EVM.jumpdests (image p) := by
  have here := local_ends (i := Pure.input p.env) (f := p.cpu) rfl stop
  unfold step EVM.Storage.step at move
  cases act : EVM.step (image p) (Pure.input p.env) p.cpu with
  | next g b =>
    rw [act] at move here
    dsimp only at move here
    unfold advance at move
    split at move <;> cases move
    exact here
  | halt g r d => rw [act] at move; dsimp only at move; split at move <;> contradiction
  | exception => rw [act] at move; contradiction
  | unsupported => rw [act] at here; exact here.elim

end Hence.World.Execution.Coverage
