import FormalEVM.DSL.ThreePool.Math
import FormalEVM.Proof.Arithmetic
import FormalEVM.IR.Dispatch

/-! Checked, stack-only arithmetic. Every operator leaves a fault flag
    above its value and transfers to the common rollback arm on failure. -/
namespace FormalEVM.ThreePool.Math
open EVM IR.Region

inductive Bin where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def Bin.eval : Bin → Nat → Nat → Option Nat
  | .add => DSL.ThreePool.Math.add
  | .sub => DSL.ThreePool.Math.sub
  | .mul => DSL.ThreePool.Math.mul
  | .div => DSL.ThreePool.Math.div

def Bin.word : Bin → Nat → Nat → Nat
  | .add,x,y => (y+x)%modulus
  | .sub,x,y => (x+modulus-y)%modulus
  | .mul,x,y => x*y%modulus
  | .div,x,y => x/y

def Bin.bad : Bin → Nat → Nat → Nat
  | .add,x,y => flag ((y+x)%modulus < y)
  | .sub,x,y => flag (x < (x+modulus-y)%modulus)
  | .mul,x,y => flag ((flag (x = 0) ||| flag (x*y%modulus / x = y)) = 0)
  | .div,_,y => flag (y = 0)

theorem Bin.fit (op : Bin) {x : Nat} (hx : x < modulus) (y : Nat) :
    op.word x y < modulus := by
  cases op
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx

private theorem inverse (x y : Nat) (pos : 0 < x) :
    x*y%modulus / x = y ↔ x*y < modulus := by
  constructor
  · intro eq
    have h := Nat.div_mul_le_self (x*y%modulus) x
    rw [eq,Nat.mul_comm y] at h
    exact Nat.lt_of_le_of_lt h (Nat.mod_lt _ (by decide))
  · intro fit
    rw [Nat.mod_eq_of_lt fit,Nat.mul_div_cancel_left _ pos]

theorem Bin.correct (op : Bin) {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    op.eval x y = if op.bad x y = 0 then some (op.word x y) else none := by
  cases op
  · change (if x+y < modulus then some (x+y) else none) = _
    simp only [bad,word,Proof.flag_zero,Nat.add_comm y x]
    by_cases bound : x+y < modulus
    · rw [Nat.mod_eq_of_lt bound]; simp [bound]
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right bound,ite_eq_right (by omega)]
  · simp only [eval,DSL.ThreePool.Math.sub,bad,word,Proof.flag_zero]
    by_cases bound : y ≤ x
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left bound,ite_eq_left (by omega)]
      rw [show x + modulus - y - modulus = x - y by omega]
    · rw [Nat.mod_eq_of_lt (by omega),ite_eq_right bound,ite_eq_right (by omega)]
  · change (if x*y < modulus then some (x*y) else none) = _
    by_cases z : x = 0
    · subst x; simp [bad,word,flag,modulus]
    simp only [bad,word,Proof.flag_zero,Nat.or_eq_zero_iff,z,not_false_eq_true,true_and,
      Decidable.not_not,inverse x y (Nat.pos_of_ne_zero z)]
    split
    · rw [Nat.mod_eq_of_lt (by assumption)]
    · rfl
  · simp only [eval,DSL.ThreePool.Math.div,bad,word,Proof.flag_zero,ite_not]

def Bin.ops : Bin → List Insn
  | .add => [.op 0x81,.op 1,.op 0x90,.op 0x81,.op 0x10]
  | .sub => [.op 0x80,.op 0x91,.op 0x90,.op 3,.op 0x80,.op 0x91,.op 0x10]
  | .mul => [.op 0x81,.op 0x81,.op 2,.op 0x91,.op 0x81,.op 0x83,.op 4,.op 0x14,
      .op 0x90,.op 0x15,.op 0x17,.op 0x15]
  | .div => [.op 0x81,.op 0x90,.op 4,.op 0x90,.op 0x15]

def Bin.gas : Bin → Nat | .add => 15 | .sub => 21 | .mul => 40 | .div => 17

local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.first
             · simp only [step,$h:ident]
               rfl
             · simp only [List.length_cons,List.length_set]; omega))

set_option maxHeartbeats 2500000 in
theorem Bin.path {c : Bytes} {pc : Nat} {i : Input} {m : Bytes} {tail : List Nat}
    (op : Bin) (room : tail.length + 5 ≤ 1024) (x y : Nat) (ok : sees c pc op.ops = true) :
    Path c i ⟨pc,x::y::tail,m⟩ op.gas
      ⟨pc+op.ops.length,op.bad x y::op.word x y::tail,m⟩ := by
  cases op <;> simp only [ops,sees,Bool.and_eq_true,decide_eq_true_eq] at ok <;> simp only [gas]
  · obtain ⟨a,b,d,e,f,_⟩ := ok
    tick a;tick b;tick d;tick e;tick f
    exact .refl _
  · obtain ⟨a,b,d,e,f,g,h,_⟩ := ok
    tick a;tick b;tick d;tick e;tick f;tick g;tick h
    exact .refl _
  · obtain ⟨a,b,d,e,f,g,h,j,k,l,n,o,_⟩ := ok
    tick a;tick b;tick d;tick e;tick f;tick g;tick h;tick j;tick k;tick l;tick n;tick o
    exact .refl _
  · obtain ⟨a,b,d,e,f,_⟩ := ok
    tick a;tick b;tick d;tick e;tick f
    exact .refl _

end FormalEVM.ThreePool.Math
