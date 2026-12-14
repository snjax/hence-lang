import FormalEVM.ThreePool.Math.Formula
import FormalEVM.IR.Checked.Return

namespace FormalEVM.ThreePool.Math
open IR.Checked
open EVM IR.Region

variable {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat} {ret pc : Nat}

def clean : Bool → List Insn
  | false => [.op 0x93,.op 0x50,.op 0x50,.op 0x50,.op 0x50,.op 0x90,.op 0x56]
  | true => [.op 0x95,.op 0x50,.op 0x50,.op 0x50,.op 0x50,.op 0x50,.op 0x50,.op 0x90,.op 0x56]

def cleanFee (inv : Bool) := if inv then 26 else 22

local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.first
             · simp only [step,$h:ident]
               rfl
             · simp only [List.length_cons,List.length_set]; omega))

theorem clean4 (ok : sees c pc (clean false) = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (v a b d e : Nat) :
    Path c i ⟨pc,v::a::b::d::e::ret::tail,m⟩ (cleanFee false) ⟨ret,v::tail,m⟩ := by
  simp only [clean,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨r,s,t,u,w,x,y,_⟩ := ok
  simp only [cleanFee,Bool.false_eq_true,↓reduceIte]
  tick r;tick s;tick t;tick u;tick w;tick x
  exact jump (by simp; omega) y target

theorem clean6 (ok : sees c pc (clean true) = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (v a b d e f g : Nat) :
    Path c i ⟨pc,v::a::b::d::e::f::g::ret::tail,m⟩ (cleanFee true) ⟨ret,v::tail,m⟩ := by
  simp only [clean,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨r,s,t,u,w,x,y,z,l,_⟩ := ok
  simp only [cleanFee,↓reduceIte]
  tick r;tick s;tick t;tick u;tick w;tick x;tick y;tick z
  exact jump (by simp; omega) l target

def Params.isD : Params → Bool
  | .inv .. => true
  | .out .. => false

theorem cleanPath {p : Params} (ok : sees c pc (clean p.isD) = true) (target : ret ∈ jumpdests c)
    (room : tail.length + 25 ≤ 1024) (v k : Nat) :
    Path c i ⟨pc,p.input k v ++ ret::tail,m⟩ (cleanFee p.isD) ⟨ret,v::tail,m⟩ := by
  cases p with
  | inv a b d u w => exact clean6 ok target room v k u w a b d
  | out a b d => exact clean4 ok target room v k a b d

end FormalEVM.ThreePool.Math
