import FormalEVM.ThreePool.Math.Stack
namespace FormalEVM.ThreePool.Math
open EVM IR.Region

/-- Branch-free selection, including indices equal to zero. -/
def choose : List Insn := [.op 0x15,.op 0x90,.op 0x82,.op 0x18,.op 2,.op 0x18]

local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.first
             · simp only [step,$h:ident]
               rfl
             · simp only [List.length_cons,List.length_set]; omega))

set_option maxHeartbeats 700000 in
theorem choosePath {c : Bytes} {pc : Nat} {i : Input} {m : Bytes} {tail : List Nat}
    {n a b : Nat} (ok : sees c pc choose = true)
    (room : tail.length + 4 ≤ 1024) (wa : a < modulus) (wb : b < modulus) :
    Path c i ⟨pc,n::a::b::tail,m⟩ 20 ⟨pc+6,(if n = 0 then a else b)::tail,m⟩ := by
  simp only [choose,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨p,q,r,s,t,u,_⟩ := ok
  have pick : (b ^^^ a) * flag (n = 0) % modulus ^^^ b = (if n = 0 then a else b) := by
    by_cases h : n = 0
    · rw [flag,ite_eq_left h,Nat.mul_one,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow wb wa),
          Nat.xor_comm b a,Nat.xor_assoc]
      simp [h]
    · simp [flag,h]
  rw [←pick]
  tick p;tick q;tick r;tick s;tick t;tick u
  exact .refl _

end FormalEVM.ThreePool.Math
