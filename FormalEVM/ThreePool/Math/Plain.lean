import FormalEVM.ThreePool.Math.Stack
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.ThreePool.Math
open EVM

/-- When a higher-level proof rules out a fault, a single arithmetic
    instruction can replace the guarded sequence. Its result here still
    uses the word semantics, so that replacing a guard needs justification. -/
inductive Plain where
  | add | sub | div | eq | lt | gt
  deriving Repr

def Plain.code : Plain → Nat
  | .add => 1 | .sub => 3 | .div => 4 | .eq => 20 | .lt => 16 | .gt => 17

def Plain.word : Plain → Nat → Nat → Nat
  | .add,x,y => (x+y)%modulus
  | .sub,x,y => (x+modulus-y)%modulus
  | .div,x,y => x/y
  | .eq,x,y => flag (x = y)
  | .lt,x,y => flag (x < y)
  | .gt,x,y => flag (x > y)

theorem Plain.fit (op : Plain) {x : Nat} (hx : x < modulus) (y : Nat) :
    op.word x y < modulus := by
  cases op
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx
  all_goals simp only [word,flag];split <;> decide

def Plain.fee : Plain → Nat | .div => 5 | _ => 3

theorem Plain.step {c : Bytes} {pc : Nat} {i : Input} {m : Bytes} {tail : List Nat}
    (op : Plain) (x y : Nat) (ok : (c[pc]?.getD 0).toNat = op.code) :
    EVM.step c i ⟨pc,x::y::tail,m⟩ = .next op.fee ⟨pc+1,op.word x y::tail,m⟩ := by
  cases op <;> simp only [EVM.step,ok,code] <;> rfl

theorem Plain.sub_word {x y : Nat} (w : x < modulus) (h : y ≤ x) :
    Plain.sub.word x y = x-y := by
  rw [word,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem pushWide {c : Bytes} {pc : Nat} {i : Input} {m : Bytes} {xs : List Nat}
    {n x : Nat} (w : 1 ≤ n ∧ n ≤ 32)
    (op : (c[pc]?.getD 0).toNat = 95+n)
    (val : read n (c.drop (pc+1)) = x) :
    step c i ⟨pc,xs,m⟩ = .next 3 ⟨pc+1+n,x::xs,m⟩ := by
  have size : width (95+n) = n := by unfold width; split <;> omega
  simp only [step,op]
  split <;> try omega
  rw [size,ite_eq_left (by omega),val]

end FormalEVM.ThreePool.Math
