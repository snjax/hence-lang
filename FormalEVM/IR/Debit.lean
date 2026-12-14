import FormalEVM.IR.Guard

namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {c : Bytes} {pc src dest x : Nat} {i : Input}

def amount (i : Input) := read 32 (i.data.drop 4)

namespace Encoding
variable {fmt : Encoding}

/-- Prices and offsets are both functions of the immediate representation.
    Each SSTORE position excludes the write itself. -/
def probePC (f : Encoding) (pc src : Nat) := pc+4+f.slot src+1
def debitPC (f : Encoding) (pc src : Nat) := f.probePC pc src+4+f.jump+1
def subPC (f : Encoding) (pc src : Nat) := pc+4+f.slot src
def addPC (f : Encoding) (pc dst : Nat) := pc+1+f.slot dst+3+f.slot dst

def fetch (f : Encoding) (c : Bytes) (pc src : Nat) :=
  sees c pc [.lit 1 4,.op 0x35,.lit (f.slot src) src,.op 0x54]

theorem fetched {s : Storage.State} {e : Storage.Env} {paid : Nat}
    (p : Storage.Plain c i e {} s paid ⟨pc,[x],[]⟩ s) (h : fmt.fetch c pc src = true) :
    Storage.Plain c i e {} s (paid + (6+fmt.fee src) + Storage.sloadCost (s.warm src))
      ⟨fmt.probePC pc src,[s.current src,amount i,x],[]⟩ (s.touch src) := by
  simp only [fetch,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,⟨d,u⟩,f,_⟩ := h
  have l : Path c i ⟨pc,[x],[]⟩ 6 ⟨pc+3,[amount i,x],[]⟩ := by
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,b]; rfl
  have r := l.trans (fmt.pushSlot (k := src) d u (by simp))
  exact Storage.join (Storage.join p (Storage.Path.ofPure r)) (load f (by simp))

def funds (f : Encoding) (c : Bytes) (pc dest : Nat) :=
  sees c pc [.op 0x81,.op 0x81,.op 0x10,.lit f.jump dest,.op 0x57]

theorem funded {a n : Nat} (h : fmt.funds c pc dest = true) (bad : reject c dest = true) :
    Path c i ⟨pc,[a,n,x],[]⟩ 22
      ⟨if n ≤ a then pc+4+fmt.jump+1 else dest,[a,n,x],[]⟩ := by
  simp only [funds,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,d,f,⟨g,v⟩,j,_⟩ := h
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  refine Path.first (g := 3) (b := ⟨pc+1,[n,a,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨pc+2,[a,n,a,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]; rfl
  refine Path.first (g := 3) (b := ⟨pc+3,[flag (a < n),a,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,f]
  refine Path.first (fmt.pushJump g v) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
  by_cases eq : a < n
  · simp only [flag,eq,Nat.not_le.mpr eq,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [flag,eq,Nat.le_of_not_gt eq,↓reduceIte]
    exact .refl _

def debit (f : Encoding) (c : Bytes) (pc src : Nat) :=
  sees c pc [.op 0x81,.op 0x90,.op 3,.lit (f.slot src) src,.op 0x55]

theorem less {a n : Nat} (h : fmt.debit c pc src = true) (fits : a < modulus) (le : n ≤ a) :
    Path c i ⟨pc,[a,n,x],[]⟩ (9+fmt.fee src) ⟨fmt.subPC pc src,[src,a-n,n,x],[]⟩ ∧
      (c[fmt.subPC pc src]?.getD 0).toNat = 0x55 := by
  simp only [debit,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,d,f,⟨g,v⟩,j,_⟩ := h
  have sub : Path c i ⟨pc,[a,n,x],[]⟩ 9 ⟨pc+3,[a-n,n,x],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+1,[n,a,n,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]; rfl
    refine Path.first (g := 3) (b := ⟨pc+2,[a,n,n,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,d]; rfl
    refine Path.first (g := 3) (b := ⟨pc+3,[a-n,n,x],[]⟩) ?_ (by simp) (.refl _)
    · simp only [step,f]
      rw [show a + modulus - n = a - n + modulus by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a n) fits)]
  exact ⟨sub.trans (fmt.pushSlot (k := src) g v (by simp)),j⟩

def credit (f : Encoding) (c : Bytes) (pc dst : Nat) :=
  sees c pc [.lit (f.slot dst) dst,.op 0x54,.op 1,.lit (f.slot dst) dst,.op 0x55,.op 0]

theorem more {s : Storage.State} {e : Storage.Env} {dst n : Nat}
    (h : fmt.credit c pc dst = true) (fits : s.current dst + n < modulus) :
    Storage.Plain c i e ⟨pc,[n,x],[]⟩ s
      (fmt.fee dst + Storage.sloadCost (s.warm dst) + (3+fmt.fee dst))
      ⟨fmt.addPC pc dst,[dst,s.current dst+n,x],[]⟩ (s.touch dst) ∧
      (c[fmt.addPC pc dst]?.getD 0).toNat = 0x55 ∧
      (c[fmt.addPC pc dst+1]?.getD 0).toNat = 0 := by
  simp only [credit,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,d,⟨f,u⟩,j,z,_⟩ := h
  refine ⟨?_,j,z⟩
  have l := fmt.pushSlot (i := i) (xs := [n,x]) (k := dst) a v (by simp)
  let p := pc+1+fmt.slot dst+1
  have add : Path c i ⟨p,[s.current dst,n,x],[]⟩ 3 ⟨p+1,[s.current dst+n,x],[]⟩ := by
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,p,d,Nat.mod_eq_of_lt fits]
  have r := add.trans (fmt.pushSlot (k := dst) f u (by simp))
  exact Storage.join (Storage.join (Storage.Path.ofPure l) (load b (by simp))) (Storage.Path.ofPure r)

end Encoding
end FormalEVM.IR.Region
