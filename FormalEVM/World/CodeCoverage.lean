import FormalEVM.EVM.InstructionSet
import FormalEVM.World.InstructionSet

/-! A single linear scan of the actual runtime. Immediate bytes may contain
    arbitrary data, even JUMPDEST. The certificate covers all legal dynamic
    jump destinations and all fallthroughs, including truncated PUSH. -/
namespace FormalEVM.World.Execution.Coverage

def opcode (n : Nat) : Bool := EVM.supported n || supportedExtra n

def localOpcode (n : Nat) : Bool :=
  opcode n && n != 0xf1 && n != 0xf4 && n != 0xfa

def scan (allowed : Nat → Bool) : Nat → Bytes → Bool
  | _, [] => true
  | 0, b :: rest => allowed b.toNat && scan allowed (EVM.width b.toNat) rest
  | k+1, _ :: rest => scan allowed k rest

def accepts (code : Bytes) := scan opcode 0 code
def localOnly (code : Bytes) := scan localOpcode 0 code

variable {allowed : Nat → Bool} {code : Bytes} {pc : Nat}

def Covered (allowed : Nat → Bool) (code : Bytes) (pc : Nat) :=
  scan allowed 0 (code.drop pc) = true

theorem first (h : scan allowed 0 code = true) : Covered allowed code 0 := h

private theorem skip (k : Nat) (bs : Bytes) :
    scan allowed k bs = scan allowed 0 (bs.drop k) := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => cases bs with
    | nil => rfl
    | cons b bs => exact ih bs

theorem current (h : Covered allowed code pc) (zero : allowed 0 = true) :
    allowed (code[pc]?.getD 0).toNat = true := by
  unfold Covered at h
  rw [← List.head?_drop]
  cases e : code.drop pc with
  | nil => exact zero
  | cons b bs =>
    rw [e, scan] at h
    exact (Bool.and_eq_true_iff.mp h).1

theorem advancePC (h : Covered allowed code pc) :
    Covered allowed code (pc + 1 + EVM.width (code[pc]?.getD 0).toNat) := by
  unfold Covered at *
  rw [← List.head?_drop, ← List.drop_drop, ← List.drop_drop]
  cases e : code.drop pc with
  | nil => simp [scan]
  | cons b bs =>
    rw [e, scan] at h
    exact (skip _ _).symm.trans (Bool.and_eq_true_iff.mp h).2

-- The same fold as EVM.jumpdests, with arbitrary starting cursor and
-- accumulator, permits checking all destinations without quadratic searches.
private def collect (s : Nat × Nat × List Nat) (b : UInt8) :=
  let (i,k,ds) := s
  if k = 0 then (i+1,EVM.width b.toNat,if b = 0x5b then i::ds else ds)
  else (i+1,k-1,ds)

private theorem destinations (bs : Bytes) (k : Nat) (ds : List Nat)
    (suffix : code.drop pc = bs) (checked : scan allowed k bs = true)
    (seen : ∀ d ∈ ds, Covered allowed code d) :
    ∀ d ∈ (bs.foldl collect (pc,k,ds)).2.2, Covered allowed code d := by
  induction bs generalizing pc k ds with
  | nil => exact seen
  | cons b bs ih =>
    have tail : code.drop (pc+1) = bs := by rw [← List.drop_drop, suffix]; rfl
    cases k with
    | succ k => exact ih k ds tail checked seen
    | zero =>
      have ok : Covered allowed code pc := by unfold Covered; rw [suffix]; exact checked
      rw [scan] at checked
      apply ih _ _ tail (Bool.and_eq_true_iff.mp checked).2
      split
      · intro d mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact ok
        · exact seen d old
      · exact seen

theorem jump (checked : scan allowed 0 code = true) (dest : pc ∈ EVM.jumpdests code) :
    Covered allowed code pc :=
  destinations code 0 [] (pc:=0) (code:=code) rfl checked (by simp) pc dest

end FormalEVM.World.Execution.Coverage
