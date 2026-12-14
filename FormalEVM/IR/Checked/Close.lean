import FormalEVM.IR.Checked.Program

namespace FormalEVM.IR.Checked
open EVM IR.Region

def close (v w : Nat) : Prop := v ≤ w+1 ∧ w ≤ v+1
instance (v w) : Decidable (close v w) := inferInstanceAs (Decidable (v ≤ w+1 ∧ w ≤ v+1))

/-- Signed difference in a word, corrected by the downward comparison.
    In particular 0 and the largest word are never treated as adjacent. -/
def consecutive (v w : Nat) : Prop :=
  ((w+modulus-v)%modulus + flag (w < v))%modulus = flag (w > v)

theorem neighbors {v w : Nat} (wv : v < modulus) (ww : w < modulus) :
    consecutive v w ↔ close v w := by
  unfold consecutive close
  by_cases less : w < v
  · have a : w+modulus-v < modulus := by omega
    rw [Nat.mod_eq_of_lt a]
    simp only [flag,ite_eq_left less,ite_eq_right (show ¬ w > v by omega)]
    by_cases hit : w+1 = v
    · rw [show w+modulus-v+1 = modulus by omega,Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · have a : (w+modulus-v)%modulus = w-v := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    rw [a]
    simp only [flag,ite_eq_right less,Nat.add_zero,Nat.mod_eq_of_lt (show w-v < modulus by omega)]
    split <;> omega

def compareOps : List Insn :=
  [.op 0x81,.op 0x81,.op 0x11,.op 0x82,.op 0x82,.op 0x10,
   .op 0x83,.op 0x83,.op 3,.op 1,.op 0x14]

def againOps : List Insn :=
  [.op 0x91,.op 0x50,.op 0x90,.op 0x91,.lit 1 1,.op 0x90,.op 3,.op 0x91,
   .op 0x82,.op 0x15,.op 0x17,.op 0x15]

variable {c : Bytes} {i : Input} {m : Bytes} {tail : List Nat} {pc entry k v w : Nat}

local macro "tick " h:ident : tactic =>
  `(tactic| (apply Path.first
             · simp only [step,$h:ident]
               rfl
             · simp only [List.length_cons,List.length_set]; omega))

set_option maxHeartbeats 1400000

private theorem flag_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : flag p = flag q := by
  by_cases hp : p
  · simp only [flag,ite_eq_left hp, ite_eq_left (h.mp hp)]
  · simp only [flag,ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

theorem comparePath (room : tail.length + 6 ≤ 1024) (wv : v < modulus) (ww : w < modulus)
    (ops : sees c pc compareOps = true) :
    Path c i ⟨pc,w::v::tail,m⟩ 33
      ⟨pc+11,flag (close v w)::w::v::tail,m⟩ := by
  simp only [compareOps,sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  obtain ⟨a,b,d,e,f,g,h,j,l,n,o,_⟩ := ops
  rw [show flag (close v w) =
      flag (((w+modulus-v)%modulus + flag (w < v))%modulus = flag (w > v)) from
    flag_eq (neighbors wv ww).symm]
  tick a;tick b;tick d;tick e;tick f;tick g;tick h;tick j;tick l;tick n;tick o
  exact .refl _

def repeatIf (k b : Nat) := flag ((flag (k = 0) ||| b) = 0)

theorem repeatIf_zero (k : Nat) (ok : Prop) [Decidable ok] :
    repeatIf k (flag ok) = 0 ↔ ok ∨ k = 0 := by
  simp only [repeatIf,Proof.flag_zero,Nat.or_eq_zero_iff]
  by_cases c : ok <;> simp [c]

theorem repeatIfPath {b : Nat} (room : tail.length + 4 ≤ 1024) (limit : k < 255)
    (ops : sees c pc againOps = true) :
    Path c i ⟨pc,b::w::v::(k+1)::tail,m⟩ 35
      ⟨pc+13,repeatIf k b::w::k::tail,m⟩ := by
  simp only [againOps,sees,Bool.and_eq_true,decide_eq_true_eq] at ops
  obtain ⟨a,b,d,e,⟨f,f'⟩,g,h,j,l,n,o,p,_⟩ := ops
  tick a;tick b;tick d;tick e
  refine Path.first (Proof.Steps.push1 f f') (by simp; omega) ?_
  tick g;tick h
  have count : (k+1+modulus-1)%modulus = k := by
    rw [show k+1+modulus-1 = k+modulus by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show k < modulus by unfold modulus; omega)]
  simp only [count]
  tick j;tick l;tick n;tick o;tick p
  exact .refl _

def again (k v w : Nat) := repeatIf k (flag (close v w))

theorem again_zero (k v w : Nat) : again k v w = 0 ↔ close v w ∨ k = 0 :=
  repeatIf_zero _ _

theorem againPath (room : tail.length + 4 ≤ 1024) (limit : k < 255)
    (ops : sees c pc againOps = true) :
    Path c i ⟨pc,flag (close v w)::w::v::(k+1)::tail,m⟩ 35
      ⟨pc+13,again k v w::w::k::tail,m⟩ :=
  repeatIfPath room limit ops

def advance (c : Bytes) (pc entry : Nat) : Bool :=
  sees c pc compareOps && sees c (pc+11) againOps &&
    sees c (pc+11+13) [.lit (size entry) entry,.op 0x57]

def nextPC (pc entry : Nat) := pc+11+13+1+size entry+1
def advanceFee (entry : Nat) := 33 + 35 + (pushFee entry + 10)

theorem advancePath (room : tail.length + 7 ≤ 1024) (limit : k < 255)
    (wv : v < modulus) (ww : w < modulus)
    (ops : advance c pc entry = true) (target : entry ∈ jumpdests c) :
    Path c i ⟨pc,w::v::(k+1)::tail,m⟩ (advanceFee entry)
      ⟨if close v w ∨ k = 0 then nextPC pc entry else entry,w::k::tail,m⟩ := by
  simp only [advance,Bool.and_eq_true] at ops
  obtain ⟨⟨a,b⟩,e⟩ := ops
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨x,y⟩,z,_⟩ := e
  simp only [←again_zero]
  exact ((comparePath (by simp; omega) wv ww a).trans
    (againPath (by omega) limit b)).trans (test (by simp; omega) x y z target)

end FormalEVM.IR.Checked
