import Hence.World.CodeProgress
import Hence.World.ExecutionOps

/-! Check local bytecode policies at instruction boundaries. The policy can
    inspect the full image and the offset of each instruction. PUSH data is
    never passed to the policy, even if a dynamic jump could target a byte
    equal to JUMPDEST in the immediate. -/
namespace Hence.IR.Auto.InstructionScan
open World World.Execution

abbrev Policy := Nat → Nat → Bool

/-- STOP, unconditional JUMP, RETURN, REVERT and INVALID have no
    fallthrough edge. Conditional jumps always keep the next edge. -/
private def endsBlock (op : Nat) := decide (op = 0 ∨ op = 0x56 ∨ op = 0xf3 ∨ op = 0xfd ∨ op = 0xfe)

private def check (accept : Policy) (blocks : Bool) : Bool → Nat → Nat → Bytes → Bool
  | _,_,_,[] => true
  | on,pc,0,b :: rest =>
    let live := on || b == 0x5b
    (!live || accept pc b.toNat) &&
      check accept blocks (live && !(blocks && endsBlock b.toNat)) (pc+1) (EVM.width b.toNat) rest
  | on,pc,n+1,_ :: rest => check accept blocks on (pc+1) n rest

/-- Strict mode runs a policy on every instruction, even in dead blocks. -/
def scan (accept : Policy) := check accept false true

/-- Require the policy from PC zero and each decoded JUMPDEST through
    the end of its block. Decode widths even when the policy is inactive. -/
def blocks (accept : Policy) (code : Bytes) := check accept true true 0 0 code

variable {rule : Policy} {mode on : Bool} {code : Bytes} {pc : Nat}

private def Suffix (rule : Policy) (mode : Bool) (code : Bytes) (pc : Nat) : Prop :=
  check rule mode true pc 0 (code.drop pc) = true

private theorem skip (k : Nat) (bs : Bytes) :
    check rule mode on pc k bs = check rule mode on (pc+k) 0 (bs.drop k) := by
  induction k generalizing pc bs with
  | zero => rfl
  | succ k ih => cases bs with
    | nil => rfl
    | cons b bs =>
      rw [check,ih,show pc+1+k = pc+(k+1) by omega]
      rfl

private theorem read (h : Suffix rule mode code pc) (zero : ∀ i, rule i 0 = true) :
    let op := (code[pc]?.getD 0).toNat
    rule pc op = true ∧ ((mode && endsBlock op) = false → Suffix rule mode code (pc+1+EVM.width op)) := by
  unfold Suffix at *
  dsimp only
  rw [← List.head?_drop, ← List.drop_drop, ← List.drop_drop]
  cases e : code.drop pc with
  | nil => simp [zero,check]
  | cons b bs =>
    rw [e,check] at h
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨ok,fun continues => ?_⟩
    change (mode && endsBlock b.toNat) = false at continues
    simp only [continues, Bool.true_or, Bool.not_false, Bool.and_true] at tail
    exact (skip _ _).symm.trans tail

-- Use the actual machine's collection order and PUSH widths. All incoming
-- jumps must land on an instruction already visited by the policy.
private def collect (s : Nat × Nat × List Nat) (b : UInt8) :=
  let (i,k,ds) := s
  if k = 0 then (i+1,EVM.width b.toNat,if b = 0x5b then i::ds else ds)
  else (i+1,k-1,ds)

private theorem destinations (bs : Bytes) (k : Nat) (ds : List Nat)
    (suffix : code.drop pc = bs) (checked : check rule mode on pc k bs = true)
    (seen : ∀ d ∈ ds, Suffix rule mode code d) :
    ∀ d ∈ (bs.foldl collect (pc,k,ds)).2.2, Suffix rule mode code d := by
  induction bs generalizing pc k ds on with
  | nil => exact seen
  | cons b bs ih =>
    have tail : code.drop (pc+1) = bs := by rw [← List.drop_drop,suffix]; rfl
    cases k with
    | succ k => exact ih k ds tail checked seen
    | zero =>
      have original := checked
      rw [check] at checked
      apply ih _ _ tail (Bool.and_eq_true_iff.mp checked).2
      split
      · intro d mem
        rcases List.mem_cons.mp mem with rfl | old
        · subst b
          unfold Suffix
          rw [suffix]
          simpa only [check,beq_self_eq_true,Bool.or_true] using original
        · exact seen d old
      · exact seen

private def End (p : Process) : Action → Prop
  | .next q => q.cpu.pc ∈ EVM.jumpdests (image p)
  | .enter _ => False
  | _ => True

private def Terminal (code : Bytes) : EVM.Action → Prop
  | .next _ q => q.pc ∈ EVM.jumpdests code
  | .unsupported => False
  | _ => True

private theorem terminal {code : Bytes} {i : EVM.Input} {f : EVM.Frame}
    (h : endsBlock (code[f.pc]?.getD 0).toNat = true) :
    Terminal code (EVM.step code i f) := by
  unfold endsBlock at h
  unfold EVM.step
  dsimp only
  rcases of_decide_eq_true h with op|op|op|op|op <;> rw [op]
  all_goals
    first | exact True.intro | skip
  all_goals
    rcases f.stack with _ | ⟨x,_|⟨y,rest⟩⟩ <;> first | exact True.intro | skip
  all_goals
    change Terminal code (if x ∈ EVM.jumpdests code then _ else _)
    split <;> first | exact True.intro | assumption

private theorem exit {p : Process} (h : endsBlock (opcode p) = true) : End p (step p) := by
  have raw := terminal (code:=image p) (f:=p.cpu) (i:=Pure.input p.env) h
  unfold step EVM.Storage.step
  cases move : EVM.step (image p) (Pure.input p.env) p.cpu <;> rw [move] at raw <;>
    dsimp only <;> first | exact True.intro | (unfold advance; split; exact True.intro; exact raw) |
      (split <;> exact True.intro) | exact False.elim raw

private theorem covered {p : Process} {j : State} {f : Frame}
    (checked : check rule mode true 0 0 code = true) (zero : ∀ i, rule i 0 = true)
    (installed : j.ledger.code f.codeAt = code) (path : Coverage.Reached (start j f) p) :
    rule p.cpu.pc ((image p)[p.cpu.pc]?.getD 0).toNat = true := by
  have jump := destinations code 0 [] (pc := 0) (code := code) rfl checked (by simp)
  rw [path.same.trans installed]
  suffices Suffix rule mode code p.cpu.pc from (read this zero).1
  induction path with
  | start => exact checked
  | @next p q before move ih =>
    by_cases done : (mode && endsBlock (opcode p)) = true
    · have dest := exit (Bool.and_eq_true_iff.mp done).2
      rw [move] at dest
      exact jump _ (by rw [← before.same.trans installed]; exact dest)
    have pc := Coverage.successor move
    unfold opcode at done
    rw [before.same.trans installed] at pc done
    rcases pc with nextPC | dest
    · rw [nextPC]; exact (read ih zero).2 (Bool.eq_false_iff.mpr done)
    exact jump _ dest
  | @returned parent ticket a before move _ ih =>
    rw [call_destination move a, before.same.trans installed]
    apply (read ih zero).2
    apply Bool.eq_false_iff.mpr
    intro done
    have last := (Bool.and_eq_true_iff.mp done).2
    rw [← before.same.trans installed] at last
    have stopped := exit (p:=parent) last
    rw [move] at stopped
    exact stopped

theorem reached {p : Process} {j : State} {f : Frame}
    (checked : scan rule 0 0 code = true) (zero : ∀ i, rule i 0 = true)
    (installed : j.ledger.code f.codeAt = code) (path : Coverage.Reached (start j f) p) :
    rule p.cpu.pc ((image p)[p.cpu.pc]?.getD 0).toNat = true :=
  covered checked zero installed path

theorem reachedBlock {p : Process} {j : State} {f : Frame}
    (checked : blocks rule code = true) (zero : ∀ i, rule i 0 = true)
    (installed : j.ledger.code f.codeAt = code) (path : Coverage.Reached (start j f) p) :
    rule p.cpu.pc ((image p)[p.cpu.pc]?.getD 0).toNat = true :=
  covered checked zero installed path

end Hence.IR.Auto.InstructionScan
