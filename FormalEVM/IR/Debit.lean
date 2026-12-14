import FormalEVM.IR.Guard

namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {c : Bytes} {pc src dest x : Nat} {i : Input}

def amount (i : Input) := read 32 (i.data.drop 4)

def fetch (c : Bytes) (pc src : Nat) :=
  sees c pc [.lit 1 4,.op 0x35,.lit 1 src,.op 0x54]

theorem fetched {s : Storage.State} {e : Storage.Env} {paid : Nat}
    (p : Storage.Plain c i e {} s paid ⟨pc,[x],[]⟩ s) (h : fetch c pc src = true) :
    Storage.Plain c i e {} s (paid + 9 + Storage.sloadCost (s.warm src))
      ⟨pc+6,[s.current src,amount i,x],[]⟩ (s.touch src) := by
  simp only [fetch,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,⟨d,u⟩,f,_⟩ := h
  have l : Path c i ⟨pc,[x],[]⟩ 9 ⟨pc+5,[src,amount i,x],[]⟩ := by
    refine Path.first (Proof.Steps.push1 a v) (by simp) ?_
    refine Path.first (g := 3) (b := ⟨pc+3,[amount i,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]; rfl
    exact Path.first (Proof.Steps.push1 d u) (by simp) (.refl _)
  exact Storage.join (Storage.join p (Storage.Path.ofPure l)) (load f (by simp))

def funds (c : Bytes) (pc dest : Nat) :=
  sees c pc [.op 0x81,.op 0x81,.op 0x10,.lit 2 dest,.op 0x57]

theorem funded {a n : Nat} (h : funds c pc dest = true) (bad : reject c dest = true) :
    Path c i ⟨pc,[a,n,x],[]⟩ 22
      ⟨if n ≤ a then pc+7 else dest,[a,n,x],[]⟩ := by
  simp only [funds,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,d,f,⟨g,v⟩,j,_⟩ := h
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  refine Path.first (g := 3) (b := ⟨pc+1,[n,a,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨pc+2,[a,n,a,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]; rfl
  refine Path.first (g := 3) (b := ⟨pc+3,[flag (a < n),a,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,f]
  refine Path.first (push2 g v) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j valid) (by simp) ?_
  by_cases eq : a < n
  · simp only [flag,eq,Nat.not_le.mpr eq,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [flag,eq,Nat.le_of_not_gt eq,↓reduceIte]
    exact .refl _

def debit (c : Bytes) (pc src : Nat) :=
  sees c pc [.op 0x81,.op 0x90,.op 3,.lit 1 src,.op 0x55]

theorem less {a n : Nat} (h : debit c pc src = true) (fits : a < modulus) (le : n ≤ a) :
    Path c i ⟨pc,[a,n,x],[]⟩ 12 ⟨pc+5,[src,a-n,n,x],[]⟩ ∧
      (c[pc+5]?.getD 0).toNat = 0x55 := by
  simp only [debit,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,d,f,⟨g,v⟩,j,_⟩ := h
  refine ⟨?_,j⟩
  refine Path.first (g := 3) (b := ⟨pc+1,[n,a,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]; rfl
  refine Path.first (g := 3) (b := ⟨pc+2,[a,n,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,d]; rfl
  refine Path.first (g := 3) (b := ⟨pc+3,[a-n,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,f]
    rw [show a + modulus - n = a - n + modulus by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a n) fits)]
  exact Path.first (Proof.Steps.push1 g v) (by simp) (.refl _)

def credit (c : Bytes) (pc dst : Nat) :=
  sees c pc [.lit 1 dst,.op 0x54,.op 1,.lit 1 dst,.op 0x55,.op 0]

theorem more {s : Storage.State} {e : Storage.Env} {dst n : Nat}
    (h : credit c pc dst = true) (fits : s.current dst + n < modulus) :
    Storage.Plain c i e ⟨pc,[n,x],[]⟩ s (3 + Storage.sloadCost (s.warm dst) + 6)
      ⟨pc+6,[dst,s.current dst+n,x],[]⟩ (s.touch dst) ∧
      (c[pc+6]?.getD 0).toNat = 0x55 ∧ (c[pc+7]?.getD 0).toNat = 0 := by
  simp only [credit,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,d,⟨f,u⟩,j,z,_⟩ := h
  refine ⟨?_,j,z⟩
  have l : Path c i ⟨pc,[n,x],[]⟩ 3 ⟨pc+2,[dst,n,x],[]⟩ :=
    Path.first (Proof.Steps.push1 a v) (by simp) (.refl _)
  have r : Path c i ⟨pc+3,[s.current dst,n,x],[]⟩ 6 ⟨pc+6,[dst,s.current dst+n,x],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+4,[s.current dst+n,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,d,Nat.mod_eq_of_lt fits]
    exact Path.first (Proof.Steps.push1 f u) (by simp) (.refl _)
  exact Storage.join (Storage.join (Storage.Path.ofPure l) (load b (by simp))) (Storage.Path.ofPure r)

end FormalEVM.IR.Region
