import FormalEVM.Exchange.ProportionMath
import FormalEVM.IR.Dispatch

namespace FormalEVM.Exchange.Proportion
open EVM IR.Region
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def products : List Insn :=
  [.op 0x5b,.op 0x80,.op 0x83,.op 2,.op 0x82,.op 0x84,.op 2,
   .op 0x86,.op 0x86,.op 0x83,.op 4,.op 1,.op 0x80,.op 0x97,.op 0x11,
   .op 0x86,.op 0x82,.op 4,.op 0x98,.op 0x96]

def tests : List Insn :=
  [.op 0x15,.op 0x17,.op 0x93,.op 0x85,.op 0x80,.op 0x15,.op 0x92,.op 4,
   .op 0x18,.op 0x17,.op 0x93,.op 0x90,.op 4,.op 0x18,.op 0x17,.op 0x17]

def bad (x y n d bonus : Nat) : Nat :=
  let a := n*x % modulus
  let b := n*y % modulus
  let u := (a/d+bonus)%modulus
  ((a/n ^^^ x) ||| (flag (d = 0) ||| flag (bonus > u))) |||
    ((b/n ^^^ y) ||| flag (n = 0))

theorem good (x y n d bonus : Nat) : bad x y n d bonus = 0 ↔ passes x y n d bonus := by
  simp only [bad,passes,Nat.or_eq_zero_iff,Proof.xor_zero,Proof.flag_zero]
  exact ⟨fun ⟨⟨a,d,c⟩,b,n⟩ => ⟨n,d,a,b,c⟩,fun ⟨n,d,a,b,c⟩ => ⟨⟨a,d,c⟩,b,n⟩⟩

private def mid (x y n d bonus ret : Nat) (tail : List Nat) :=
  let a := n*x % modulus
  let b := n*y % modulus
  let u := (a/d+bonus)%modulus
  d :: flag (bonus > u) :: b :: a :: x :: y :: n :: ret :: u :: (b/d) :: tail

def values (x y n d bonus : Nat) (tail : List Nat) :=
  (((n*x%modulus)/d+bonus)%modulus) :: ((n*y%modulus)/d) :: tail

variable {c : Bytes} {pc : Nat} {i : Input} {m : Bytes} {tail : List Nat}

local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.first
             · simp only [step,$h:ident]
               rfl
             · simp only [List.length_cons,List.length_set]; omega))

private theorem first (room : tail.length + 11 ≤ 1024) (x y n d bonus ret : Nat)
    (ok : sees c pc products = true) :
    Path c i ⟨pc,x::y::n::d::bonus::ret::tail,m⟩ 66
      ⟨pc+20,mid x y n d bonus ret tail,m⟩ := by
  simp only [products,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,e,f,g,h,j,k,l,o,p,q,r,s,t,u,v,w,aa,ab,_⟩ := ok
  tick a; tick b; tick e; tick f; tick g; tick h; tick j; tick k; tick l; tick o
  tick p; tick q; tick r; tick s; tick t; tick u; tick v; tick w; tick aa; tick ab
  exact .refl _

private theorem rest (room : tail.length + 11 ≤ 1024) (x y n d bonus ret : Nat)
    (ok : sees c pc tests = true) :
    Path c i ⟨pc,mid x y n d bonus ret tail,m⟩ 52
      ⟨pc+16,bad x y n d bonus::ret::values x y n d bonus tail,m⟩ := by
  simp only [tests,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,e,f,g,h,j,k,l,o,p,q,r,s,t,u,_⟩ := ok
  unfold mid
  tick a; tick b; tick e; tick f; tick g; tick h; tick j; tick k
  tick l; tick o; tick p; tick q; tick r; tick s; tick t; tick u
  exact .refl _

theorem prefixPath (room : tail.length + 11 ≤ 1024) (x y n d bonus ret : Nat)
    (start : sees c pc products = true) (endOps : sees c (pc+20) tests = true) :
    Path c i ⟨pc,x::y::n::d::bonus::ret::tail,m⟩ 118
      ⟨pc+36,bad x y n d bonus::ret::values x y n d bonus tail,m⟩ :=
  (first room x y n d bonus ret start).trans (rest room x y n d bonus ret endOps)

end FormalEVM.Exchange.Proportion
