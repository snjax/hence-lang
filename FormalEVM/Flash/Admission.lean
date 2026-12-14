import FormalEVM.World.Examples.FlashWire
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.Flash
open World World.Examples.Flash
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

inductive Method where
  | fees | repay | loan
  deriving DecidableEq, Repr

def signature : Method → DSL.Signature
  | .fees => ⟨"feesPaid",[],.uint,.view⟩
  | .repay => ⟨"repay",[.uint],.bool,.nonpayable⟩
  | .loan => ⟨"loan",[.address,.uint],.uint,.nonpayable⟩

theorem complete : DSL.Examples.Flash.abi.functions = [.fees,.repay,.loan].map signature ∧
    sites[2]? = some onFlash ∧ onFlash.policy = .callback ["repay"] "flash" := by
  exact ⟨by decide +kernel,declared.1,rfl⟩

def id : Method → Nat
  | .fees => 0xa2879e72
  | .repay => 0x371fd8e6
  | .loan => 0x185cc751

theorem binding (m : Method) :
    EVM.methodID (signature m).canonical = id m := by cases m <;> decide +kernel

def arg (i : EVM.Input) (off : Nat) := EVM.read 32 (i.data.drop off)

def args (i : EVM.Input) : Method → List Nat
  | .fees => []
  | .repay => [arg i 4]
  | .loan => [arg i 4,arg i 36]

def Decodes (m : Method) (i : EVM.Input) :=
  i.value = 0 ∧ 4 + 32 * (signature m).inputs.length ≤ i.data.length ∧
  EVM.methodID (signature m).canonical = EVM.read 4 i.data ∧
  (signature m).accepts (args i m) = true

theorem unique {i : EVM.Input} {m n : Method}
    (h : Decodes m i) (k : Decodes n i) : m = n := by
  have same := h.2.2.1.trans k.2.2.1.symm
  rw [binding,binding] at same
  cases m <;> cases n <;> first | rfl | contradiction

theorem fees_iff (i : EVM.Input) :
    Decodes .fees i ↔ i.value = 0 ∧ 4 ≤ i.data.length ∧ id .fees = EVM.read 4 i.data := by
  rw [Decodes,binding]
  simp [signature,DSL.Signature.accepts,args]

theorem repay_iff (i : EVM.Input) :
    Decodes .repay i ↔ i.value = 0 ∧ 36 ≤ i.data.length ∧ id .repay = EVM.read 4 i.data := by
  have a : arg i 4 < 2^256 := EVM.read_lt 32 _
  rw [Decodes,binding]
  simp [signature,DSL.Signature.accepts,args,DSL.Ty.fits,a]

theorem loan_iff (i : EVM.Input) :
    Decodes .loan i ↔ i.value = 0 ∧ 68 ≤ i.data.length ∧ id .loan = EVM.read 4 i.data ∧
      arg i 4 >>> 160 = 0 := by
  have b : arg i 36 < 2^256 := EVM.read_lt 32 _
  rw [Decodes,binding]
  simp [signature,DSL.Signature.accepts,args,DSL.Ty.fits,b,Nat.shiftRight_eq_div_pow,
    Nat.div_eq_zero_iff_lt (by decide : 0 < 2^160)]

def closed := 2^160

/-- The lender profile reserves names in the callback list for that phase
    only. While a nonzero phase word is set, even the view is unavailable.
    The low 160 bits store the permitted caller. The closed sentinel is
    outside the range of every possible CALLER. -/
def Gate (lock sender : Nat) : Method → Prop
  | .fees | .loan => lock = 0
  | .repay => lock ≠ 0 ∧ sender = lock

def Allowed (lock : Nat) (f : Frame) (m : Method) :=
  Decodes m (Pure.input f) ∧ Gate lock f.sender.val m ∧ (m = .fees ∨ f.readOnly = false)

def query (f : Frame) (m : Method) : Phase.Query :=
  ⟨f.owner,f.sender,(signature m).name,args (Pure.input f) m,f.readOnly⟩

/-- The active phase agrees exactly with the DSL interaction's callback
    authorization. This profile chooses the deny-all policy for reads. -/
theorem active_iff {a : Address} {f : Frame} {m : Method} (nz : a.val ≠ 0)
    (loc : f.owner = lender) (n : Nat) (w : Book) :
    Allowed a.val f m ↔ Decodes m (Pure.input f) ∧
      Phase.Permits (phase (principal a n) w) (query f m) "flash" := by
  cases m <;> simp [Allowed,Gate,nz,Phase.Permits,phase,principal,query,signature,loc,Fin.ext_iff]

theorem sealed (f : Frame) (m : Method) : ¬ Allowed closed f m := by
  have h : f.sender.val ≠ closed := Nat.ne_of_lt f.sender.isLt
  cases m <;> simp [Allowed, Gate,h,show closed ≠ 0 by decide]

end FormalEVM.Flash
