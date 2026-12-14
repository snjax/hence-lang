import FormalEVM.Token.Dispatch

namespace FormalEVM.Token
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def arg (i : Input) (offset : Nat) := read 32 (i.data.drop offset)

/-- ABI words in declaration order. ABI arity and types are checked against
    the actual signatures of the DSL, independently of the generated paths. -/
def arguments (m : Method) (i : Input) :=
  match m with
  | .balanceOf => [arg i 4]
  | .allowance | .transfer | .approve => [arg i 4, arg i 36]
  | .transferFrom => [arg i 4, arg i 36, arg i 68]
  | _ => []

def Decodes (m : Method) (i : Input) : Prop :=
  Accepts m i ∧ (method m).toSignature.accepts (arguments m i) = true

theorem unambiguous {m n : Method} {i : Input} (a : Decodes m i) (b : Decodes n i) :
    m = n := unique a.1 b.1

def dirty (m : Method) (i : Input) : Nat :=
  match m with
  | .balanceOf | .transfer | .approve => arg i 4 >>> 160
  | .allowance => (arg i 36 ||| arg i 4) >>> 160
  | .transferFrom => (arg i 4 ||| arg i 36) >>> 160
  | _ => 0

def inputTypes : Method → List DSL.Ty
  | .balanceOf => [.address]
  | .allowance => [.address,.address]
  | .transfer | .approve => [.address,.uint]
  | .transferFrom => [.address,.address,.uint]
  | _ => []

theorem typed (m : Method) : (method m).toSignature.inputs = inputTypes m := by
  cases m <;> rfl

theorem cleanInputs (m : Method) (i : Input) (sig : DSL.Signature)
    (types : sig.inputs = inputTypes m) :
    dirty m i = 0 ↔ sig.accepts (arguments m i) = true := by
  have h36 : arg i 36 < 2^256 := read_lt 32 _
  have h68 : arg i 68 < 2^256 := read_lt 32 _
  have h : ∀ n : Nat, n >>> 160 = 0 ↔ n < 2^160 := fun n => by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide)]
  unfold DSL.Signature.accepts
  rw [types]
  cases m <;> simp [inputTypes,arguments,dirty,Nat.shiftRight_or_distrib,
    Nat.or_eq_zero_iff,h,DSL.Ty.fits,h36,h68,and_comm]

theorem clean (m : Method) (i : Input) :
    dirty m i = 0 ↔ (method m).toSignature.accepts (arguments m i) = true :=
  cleanInputs m i _ (typed m)

def addressCost : Method → Nat
  | .balanceOf => 36
  | .allowance => 45
  | .transfer | .approve => 28
  | .transferFrom => 40
  | _ => 0

def resume (m : Method) : Nat :=
  match m with
  | .balanceOf => 219
  | .allowance => 169
  | .transfer => 389
  | .approve => 517
  | .transferFrom => 434
  | _ => (header m).body

def stack (m : Method) (i : Input) : List Nat :=
  match m with
  | .transfer | .approve => [arg i 4]
  | .transferFrom => [arg i 4,arg i 36]
  | _ => []

def memory (m : Method) (i : Input) : Bytes :=
  match m with
  | .balanceOf | .allowance => put [] 0 (write 32 (arg i 4))
  | _ => []

def AddressPath (m : Method) (i : Input) :=
  Path code i ⟨(header m).body,[],[]⟩ (addressCost m)
    ⟨if dirty m i = 0 then resume m else 48,stack m i,memory m i⟩

theorem lastGuard (i : Input) (pc cond : Nat) (s : List Nat) (mem : Bytes)
    (op : (code[pc]?.getD 0).toNat = 0x57) :
    step code i ⟨pc,48::cond::s,mem⟩ =
      .next 10 ⟨if cond = 0 then pc+1 else 48,s,mem⟩ := by
  have h : 48 ∈ jumpdests code := by rw [destinations]; decide
  simp only [step,op,ite_eq_left h]
  split <;> rfl

end FormalEVM.Token
