import FormalEVM.ThreePool.Math.Formula

namespace FormalEVM.ThreePool.Math
open EVM IR.Region

/-- At a fault PC the caller can share a single four-byte revert site.
    A successful return consumes the dynamic destination as well as all
    internal temporaries. No restriction is placed on the caller's memory. -/
def Returned (c : Bytes) (i : Input) (m : Bytes) (tail : List Nat) (reject ret pc : Nat)
    (xs : List Nat) (paid : Nat) : Option Nat → Prop
  | some y => y < modulus ∧ Path c i ⟨pc,xs++ret::tail,m⟩ paid ⟨ret,y::tail,m⟩
  | none => ∃ ys : List Nat, ys.length ≤ 1022 ∧ Path c i ⟨pc,xs++ret::tail,m⟩ paid ⟨reject,ys,m⟩

variable {c : Bytes} {i : Input} {m : Bytes} {tail xs ys : List Nat}
  {reject ret pc dest paid cost : Nat} {result : Option Nat}

theorem Returned.before (h : Returned c i m tail reject ret dest ys cost result)
    (p : Path c i ⟨pc,xs++ret::tail,m⟩ paid ⟨dest,ys++ret::tail,m⟩) :
    Returned c i m tail reject ret pc xs (paid+cost) result := by
  cases result with
  | none =>
    obtain ⟨zs,l,h⟩ := h
    exact ⟨zs,l,p.trans h⟩
  | some y => exact ⟨h.1,p.trans h.2⟩

theorem Runs.after {α : Type} {out : Option α} {stack : α → List Nat}
    {gas : α → Nat} {next : α → Option Nat}
    (p : Runs c i m (ret::tail) reject pc xs dest paid (do let a ← out; return stack a))
    (q : ∀ a, out = some a → Words (stack a) →
      Returned c i m tail reject ret dest (stack a) (gas a) (next a)) :
    Returned c i m tail reject ret pc xs (paid+(out.map gas).getD 0) (out >>= next) := by
  cases out with
  | none => exact p
  | some a => exact (q a rfl p.1).before p.2

theorem destination (op : (c[pc]?.getD 0).toNat = 0x5b) (room : xs.length ≤ 1024) :
    Path c i ⟨pc,xs,m⟩ 1 ⟨pc+1,xs,m⟩ := by
  refine Path.first (g:=1) ?_ (by simp; assumption) (.refl _)
  simp only [step,op]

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
