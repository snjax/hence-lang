import FormalEVM.IR.Auto.CreateBoot
import FormalEVM.IR.Auto.CheckCreated

/-! Complete the zero-value CREATE block when initialization is forbidden.
    Depth and nonce failures return the unused child gas. A collision consumes
    the forwarded gas. Both paths must still pay for the checked zero branch. -/
namespace FormalEVM.IR.Auto.CreateRefusal
open EVM World.Execution CreateBoot

private abbrev fatal (p : Process) (boot : Bytes) : Prop :=
  p.env.readOnly ∨ boot.length > 49152 ∨ p.env.gas < LocalCreate.cost boot 0 boot.length

private abbrev refused (p : Process) : Prop :=
  p.journal.depth + 1 > 1024 ∨ p.journal.ledger.nonce p.env.owner ≥ 2^64 - 1

def remaining (p : Process) (boot : Bytes) :=
  let budget := p.env.gas - LocalCreate.cost boot 0 boot.length
  if refused p then budget else budget / 64

def receipt (j : State) (p : Process) (boot : Bytes) : Option Outcome :=
  if fatal p boot then some ⟨j,.exception,0,p.observations⟩
  else Gate.rejected j {p with env := {p.env with gas := remaining p boot}} 24

variable {p : Process} {code boot : Bytes} {key fuel : Nat} {j : State}

private def failed (p : Process) (boot : Bytes) (key : Nat) :=
  resumed p 0 boot.length [key] (if refused p then p.journal else attempted p)
    0 (remaining p boot)

private theorem failure (bad : ¬ Ready p) (mem : p.cpu.memory = boot) :
    LocalCreate.create p 0 0 boot.length [key] =
      if fatal p boot then .halt .exception 0 else .next (failed p boot key) := by
  rw [LocalCreate.create,mem]
  dsimp only
  by_cases stop : fatal p boot
  · rw [ite_eq_left stop,ite_eq_left stop]
  rw [ite_eq_right stop,ite_eq_right stop]
  simp only [Nat.not_lt_zero, false_or]
  have reserve : ∀ b : Nat, b - (b - b / 64) = b / 64 := by intro b; omega
  have returned : ∀ b : Nat, b / 64 + (b - b / 64) = b := by intro b; omega
  by_cases early : refused p
  · rw [ite_eq_left early]
    simp only [LocalCreate.pushResult,failed,resumed,remaining,early,↓reduceIte,mem,reserve,returned]
  have collision : p.journal.ledger.nonce (destination p) ≠ 0 ∨
      p.journal.ledger.code (destination p) ≠ [] := by
    by_cases vacant : p.journal.ledger.nonce (destination p) = 0
    · exact .inr fun blank => bad ⟨Bool.eq_false_iff.mpr (fun ro => stop (.inl ro)),
        Nat.le_of_not_lt (fun d => early (.inl d)),Nat.lt_of_not_ge (fun n => early (.inr n)),
        vacant,blank⟩
    exact .inl vacant
  unfold destination at collision
  rw [ite_eq_right early,ite_eq_left collision]
  simp only [LocalCreate.pushResult,failed,resumed,remaining,early,↓reduceIte,mem,reserve,Nat.add_zero]
  rfl

theorem drive (bad : ¬ Ready p) (img : image p = code)
    (op : (code[p.cpu.pc]?.getD 0) = 0xf0) (cpu : p.cpu.stack = [0,0,boot.length,key])
    (mem : p.cpu.memory = boot) (test : CheckCreated.check code (p.cpu.pc+1) = true)
    (room : p.env.gas < fuel) :
    LocalCreate.drive j fuel p = receipt j p boot := by
  cases fuel with
  | zero => omega
  | succ n =>
    rw [LocalCreate.drive,LocalCreate.step,img,op,ite_eq_left rfl,cpu]
    dsimp only
    rw [failure bad mem,receipt]
    by_cases stop : fatal p boot
    · simp only [stop,↓reduceIte]; rfl
    simp only [stop,↓reduceIte]
    have paid : LocalCreate.cost boot 0 boot.length ≤ p.env.gas :=
      Nat.le_of_not_lt (fun h => stop (.inr (.inr h)))
    have low : (failed p boot key).env.gas < n := by
      change remaining p boot < n
      have pos : 0 < LocalCreate.cost boot 0 boot.length := by unfold LocalCreate.cost; omega
      unfold remaining
      dsimp only
      split <;> omega
    have here : image (failed p boot key) = code := by
      unfold failed
      split <;> exact img
    exact CheckCreated.zero (key := key) test here rfl low

theorem rollback {o : Outcome} (h : receipt j p boot = some o) :
    o.pending = j ∧ o.observed = p.observations ∧ (o.exit = .exception ∨ o.exit = .reverted []) := by
  unfold receipt Gate.rejected at h
  split at h <;> (try split at h) <;> cases h <;> simp

end FormalEVM.IR.Auto.CreateRefusal
