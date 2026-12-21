import Hence.World.CodeProgress

/-! Check local bytecode policies at instruction boundaries. The policy can
    inspect the full image and the offset of each instruction. PUSH data is
    never passed to the policy, even if a dynamic jump could target a byte
    equal to JUMPDEST in the immediate. -/
namespace Hence.IR.Auto.InstructionScan
open World World.Execution

abbrev Policy := Nat → Nat → Bool

def scan (accept : Policy) : Nat → Nat → Bytes → Bool
  | _,_,[] => true
  | pc,0,b :: rest => accept pc b.toNat && scan accept (pc+1) (EVM.width b.toNat) rest
  | pc,n+1,_ :: rest => scan accept (pc+1) n rest

variable {rule : Policy} {code : Bytes} {pc : Nat}

private def Suffix (rule : Policy) (code : Bytes) (pc : Nat) : Prop :=
  scan rule pc 0 (code.drop pc) = true

private theorem skip (k : Nat) (bs : Bytes) :
    scan rule pc k bs = scan rule (pc+k) 0 (bs.drop k) := by
  induction k generalizing pc bs with
  | zero => rfl
  | succ k ih => cases bs with
    | nil => rfl
    | cons b bs =>
      rw [scan,ih,show pc+1+k = pc+(k+1) by omega]
      rfl

private theorem read (h : Suffix rule code pc) (zero : ∀ i, rule i 0 = true) :
    let op := (code[pc]?.getD 0).toNat
    rule pc op = true ∧ Suffix rule code (pc+1+EVM.width op) := by
  unfold Suffix at *
  dsimp only
  rw [← List.head?_drop, ← List.drop_drop, ← List.drop_drop]
  cases e : code.drop pc with
  | nil => simp [zero,scan]
  | cons b bs =>
    rw [e,scan] at h
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ok,(skip _ _).symm.trans tail⟩

-- Use the actual machine's collection order and PUSH widths. All incoming
-- jumps must land on an instruction already visited by the policy.
private def collect (s : Nat × Nat × List Nat) (b : UInt8) :=
  let (i,k,ds) := s
  if k = 0 then (i+1,EVM.width b.toNat,if b = 0x5b then i::ds else ds)
  else (i+1,k-1,ds)

private theorem destinations (bs : Bytes) (k : Nat) (ds : List Nat)
    (suffix : code.drop pc = bs) (checked : scan rule pc k bs = true)
    (seen : ∀ d ∈ ds, Suffix rule code d) :
    ∀ d ∈ (bs.foldl collect (pc,k,ds)).2.2, Suffix rule code d := by
  induction bs generalizing pc k ds with
  | nil => exact seen
  | cons b bs ih =>
    have tail : code.drop (pc+1) = bs := by rw [← List.drop_drop,suffix]; rfl
    cases k with
    | succ k => exact ih k ds tail checked seen
    | zero =>
      have ok : Suffix rule code pc := by unfold Suffix; rw [suffix]; exact checked
      rw [scan] at checked
      apply ih _ _ tail (Bool.and_eq_true_iff.mp checked).2
      split
      · intro d mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact ok
        · exact seen d old
      · exact seen

theorem reached {p : Process} {j : State} {f : Frame}
    (checked : scan rule 0 0 code = true) (zero : ∀ i, rule i 0 = true)
    (installed : j.ledger.code f.codeAt = code) (path : Coverage.Reached (start j f) p) :
    rule p.cpu.pc ((image p)[p.cpu.pc]?.getD 0).toNat = true := by
  rw [path.same.trans installed]
  suffices Suffix rule code p.cpu.pc from (read this zero).1
  induction path with
  | start => exact checked
  | next before move ih =>
    have pc := Coverage.successor move
    rw [before.same.trans installed] at pc
    rcases pc with nextPC | dest
    · rw [nextPC]; exact (read ih zero).2
    exact destinations code 0 [] (pc := 0) (code := code) rfl checked (by simp) _ dest
  | @returned parent ticket a before move _ ih =>
    rw [call_destination move a, before.same.trans installed]
    exact (read ih zero).2

end Hence.IR.Auto.InstructionScan
