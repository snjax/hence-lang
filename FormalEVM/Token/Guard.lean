import FormalEVM.Token.Methods
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.Token
open EVM

def Accepts (m : Method) (i : Input) : Prop :=
  i.value = 0 ∧ 4 + 32 * (method m).inputs.length ≤ i.data.length ∧
    sig i = methodID (method m).toSignature.canonical

instance (m : Method) (i : Input) : Decidable (Accepts m i) := by
  unfold Accepts
  infer_instance

theorem selected {i : Input} {m : Method} (h : Accepts m i) :
    bucket (slot (sig i)) = some m := by
  rw [h.2.2, ← (binding m).1]
  exact (binding m).2.2.2

theorem unique {i : Input} {m n : Method} (hm : Accepts m i) (hn : Accepts n i) :
    m = n := Option.some.inj ((selected hm).symm.trans (selected hn))

def failed (m : Method) (i : Input) :=
  let bad := i.value ||| ((header m).selector ^^^ sig i)
  if (header m).size = 4 then bad else flag (i.data.length < (header m).size) ||| bad

theorem short (xs : Bytes) (h : xs.length < 4) : read 4 xs % 256 = 0 := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] =>
    simp [EVM.read,Nat.add_mod,Nat.mul_mod]
  | _::_::_::_::_ => simp at h; omega

theorem checked (m : Method) (i : Input) : failed m i = 0 ↔ Accepts m i := by
  obtain ⟨id,size,last,_⟩ := binding m
  unfold Accepts failed
  rw [← id,← size]
  have min : sig i = (header m).selector → 4 ≤ i.data.length := by
    intro eq
    by_cases h : i.data.length < 4
    · exact (last (eq ▸ short i.data h)).elim
    · omega
  dsimp only
  split <;> simp only [Nat.or_eq_zero_iff, Proof.xor_zero, Proof.flag_zero, Nat.not_lt] <;> grind

def preCost (m : Method) := if (header m).size = 4 then 15 else 26

def ToBranch (m : Method) (i : Input) :=
  Path code i ⟨(header m).start,[sig i],[]⟩ (preCost m)
    ⟨(header m).body - 1,[48,failed m i],[]⟩

theorem opcode (m : Method) : (code[(header m).body-1]?.getD 0).toNat = 87 := by
  cases m <;> decide +kernel

theorem branch (m : Method) (i : Input) (c : Nat) :
    step code i ⟨(header m).body-1,[48,c],[]⟩ =
      .next 10 ⟨if c = 0 then (header m).body else 48,[],[]⟩ := by
  have h : 48 ∈ jumpdests code := by rw [destinations]; decide
  have k : (header m).body - 1 + 1 = (header m).body := by cases m <;> decide
  simp only [step,opcode,k,ite_eq_left h]
  split <;> rfl

end FormalEVM.Token
