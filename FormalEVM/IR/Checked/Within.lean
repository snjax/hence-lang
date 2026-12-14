import FormalEVM.IR.Checked.Close

/-! Branch-free comparison with a constant absolute tolerance. The two
    common tolerances (equality and one unit) have shorter encodings. -/
namespace FormalEVM.IR.Checked.Within
open EVM IR.Region

private def difference (v w : Nat) :=
  let d := (w+modulus-v)%modulus
  let t := d * flag (w < v) % modulus
  ((d+modulus-t)%modulus+modulus-t)%modulus

private theorem exactDifference {v w : Nat} (wv : v < modulus) (ww : w < modulus) :
    difference v w = (w-v) + (v-w) := by
  unfold difference
  by_cases less : w < v
  · have h : w+modulus-v < modulus := by omega
    simp only [flag,ite_eq_left less,Nat.mul_one,Nat.mod_eq_of_lt h]
    rw [show w+modulus-v+modulus-(w+modulus-v) = modulus by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · have h : (w+modulus-v)%modulus = w-v :=
      Plain.sub_word ww (by omega)
    simp only [h,flag,ite_eq_right less,Nat.mul_zero,Nat.zero_mod,Nat.sub_zero,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show w-v < modulus by omega)]
    omega

private theorem hit {v w eps : Nat} (wv : v < modulus) (ww : w < modulus) :
    flag (v ≤ w+eps ∧ w ≤ v+eps) = flag (flag (eps < difference v w) = 0) := by
  rw [exactDifference wv ww]
  have h : flag (eps < w-v+(v-w)) = 0 ↔ v ≤ w+eps ∧ w ≤ v+eps := by
    rw [Proof.flag_zero]; omega
  rw [flag,flag]
  by_cases good : v ≤ w + eps ∧ w ≤ v + eps
  · rw [ite_eq_left good,ite_eq_left (h.mpr good)]
  · rw [ite_eq_right good,ite_eq_right (mt h.mp good)]

def distanceOps : List Insn :=
  [.op 0x81,.op 0x81,.op 3,.op 0x82,.op 0x82,.op 0x10,
   .op 0x81,.op 2,.op 0x80,.op 0x91,.op 3,.op 3]

def literalSize (eps : Nat) := eps.log2 / 8 + 1

def check (c : Bytes) (pc eps : Nat) : Bool :=
  if eps = 0 then sees c pc [.op 0x81,.op 0x81,.op 0x14]
  else if eps = 1 then sees c pc compareOps
  else decide (1 ≤ literalSize eps ∧ literalSize eps ≤ 32) &&
    sees c pc distanceOps &&
    sees c (pc+12) [.lit (literalSize eps) eps,.op 0x10,.op 0x15]

def width (eps : Nat) := if eps = 0 then 3 else if eps = 1 then 11 else 12+1+literalSize eps+1+1
def fee (eps : Nat) := if eps = 0 then 9 else if eps = 1 then 33 else 47

variable {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat} {pc entry k v w eps : Nat}

local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.first
             · simp only [step,$h:ident]
               rfl
             · simp only [List.length_cons,List.length_set]; omega))

set_option maxHeartbeats 1600000

private theorem distance (room : tail.length + 6 ≤ 1024)
    (ops : sees c pc distanceOps = true) :
    Path c i ⟨pc,w::v::tail,m⟩ 38 ⟨pc+12,difference v w::w::v::tail,m⟩ := by
  simp only [distanceOps,sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  obtain ⟨a,b,d,e,f,g,h,j,l,n,o,p,_⟩ := ops
  tick a;tick b;tick d;tick e;tick f;tick g;tick h;tick j;tick l;tick n;tick o;tick p
  exact .refl _

theorem path (room : tail.length + 6 ≤ 1024) (wv : v < modulus) (ww : w < modulus)
    (ops : check c pc eps = true) :
    Path c i ⟨pc,w::v::tail,m⟩ (fee eps)
      ⟨pc+width eps,flag (v ≤ w+eps ∧ w ≤ v+eps)::w::v::tail,m⟩ := by
  by_cases zero : eps = 0
  · subst eps
    simp only [check,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at ops
    obtain ⟨a,b,d,_⟩ := ops
    have eq : flag (v ≤ w+0 ∧ w ≤ v+0) = flag (w = v) := by
      simp only [flag]; split <;> split <;> omega
    rw [eq,show fee 0 = 9 by rfl]
    tick a;tick b;tick d
    exact .refl _
  by_cases one : eps = 1
  · subst eps
    exact comparePath room wv ww ops
  simp only [check,width,fee,zero,one,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ops ⊢
  obtain ⟨⟨size,dist⟩,rest⟩ := ops
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at rest
  obtain ⟨⟨p,r⟩,a,b,_⟩ := rest
  rw [hit wv ww]
  refine (distance (by omega) dist).trans (extra:=9) ?_
  refine Path.first (pushWide size p r) (by simp;omega) ?_
  tick a;tick b
  rw [←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
  exact .refl _

def advance (c : Bytes) (pc entry eps : Nat) : Bool :=
  check c pc eps && sees c (pc+width eps) againOps &&
    sees c (pc+width eps+13) [.lit (size entry) entry,.op 0x57]

def nextPC (pc entry eps : Nat) := pc+width eps+13+1+size entry+1
def advanceFee (entry eps : Nat) := fee eps + 35 + (pushFee entry + 10)

theorem advancePath (room : tail.length + 7 ≤ 1024) (limit : k < 255)
    (wv : v < modulus) (ww : w < modulus)
    (ops : advance c pc entry eps = true) (target : entry ∈ jumpdests c) :
    Path c i ⟨pc,w::v::(k+1)::tail,m⟩ (advanceFee entry eps)
      ⟨if (v ≤ w+eps ∧ w ≤ v+eps) ∨ k = 0 then nextPC pc entry eps else entry,w::k::tail,m⟩ := by
  simp only [advance,Bool.and_eq_true] at ops
  obtain ⟨⟨a,b⟩,e⟩ := ops
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨x,y⟩,z,_⟩ := e
  simp only [←repeatIf_zero]
  exact ((path (by simp; omega) wv ww a).trans
    (repeatIfPath (by omega) limit b)).trans (test (by simp; omega) x y z target)

end FormalEVM.IR.Checked.Within
