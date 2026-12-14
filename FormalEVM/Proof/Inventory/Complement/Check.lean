import FormalEVM.Proof.Inventory.Complement.Code

/- The EVM stack retains the original physical balance throughout the funding
   check. In the complementary direction the guard compares n to total - v
   before computing v + n, so modular overflow cannot bypass it. -/
namespace FormalEVM.Proof.Inventory.Complement
open EVM IR.Region
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {c : Bytes} {i : Input} {pc dest total x paid n v : Nat} {other : Bool}
  {s : Storage.State} {e : Storage.Env}

def questionFee (s : Storage.State) (paid total : Nat) (other : Bool) :=
  paid + 8 + Storage.sloadCost (s.warm 0) + 6 + projectFee total other + 16

private theorem prepare
    (ok : sees c pc [.lit 1 4,.op 0x35,.op 0x5f,.op 0x54,.op 0x81,.op 0x81] = true)
    (p : Path c i {} paid ⟨pc,[x],[]⟩) :
    Storage.Plain c i e {} s (paid + 8 + Storage.sloadCost (s.warm 0) + 6)
      ⟨pc+7,[s.current 0,amount i,s.current 0,amount i,x],[]⟩ (s.touch 0) := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,four⟩,b,d,f,j,k,_⟩ := ok
  have pre : Path c i ⟨pc,[x],[]⟩ 8 ⟨pc+4,[0,amount i,x],[]⟩ := by
    refine Path.first (Steps.push1 a four) (by simp) ?_
    refine Path.first (g := 3) (b := ⟨pc+3,[amount i,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,b]; rfl
    refine Path.first (g := 2) ?_ (by simp) (.refl _)
    simp only [step,d]
  have dup : Path c i ⟨pc+5,[s.current 0,amount i,x],[]⟩ 6
      ⟨pc+7,[s.current 0,amount i,s.current 0,amount i,x],[]⟩ := by
    refine Path.first (g := 3) (b := ⟨pc+6,[amount i,s.current 0,amount i,x],[]⟩) ?_ (by simp) ?_
    · simp only [step,j]; rfl
    refine Path.first (g := 3) ?_ (by simp) (.refl _)
    simp only [step,k]; rfl
  exact Storage.join (Storage.join (Storage.Path.ofPure (p.trans pre)) (load f (by simp)))
    (Storage.Path.ofPure dup)

private theorem compareAmount {a : Nat}
    (h : sees c pc [.op 0x10,.lit 1 dest,.op 0x57] = true) (bad : reject c dest = true) :
    Path c i ⟨pc,[a,n,v,n,x],[]⟩ 16 ⟨if n ≤ a then pc+4 else dest,[v,n,x],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨b,⟨g,j⟩,k,_⟩ := h
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2
  refine Path.first (g := 3) (b := ⟨pc+1,[flag (a < n),v,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,b]
  refine Path.first (Steps.push1 g j) (by simp) ?_
  refine Path.first (Steps.conditional k valid) (by simp) ?_
  by_cases eq : a < n
  · simp only [flag,eq,Nat.not_le.mpr eq,↓reduceIte,Nat.one_ne_zero]
    exact .refl _
  · simp only [flag,eq,Nat.le_of_not_gt eq,↓reduceIte]
    exact .refl _

theorem inquire (ok : moveCode c pc dest total other = true) (bad : reject c dest = true)
    (le : s.current 0 ≤ total) (fits : total < modulus) (p : Path c i {} paid ⟨pc,[x],[]⟩) :
    Storage.Plain c i e {} s (questionFee s paid total other)
      ⟨if amount i ≤ project total other (s.current 0) then projectEnd (pc+7) total other+4 else dest,
        [s.current 0,amount i,x],[]⟩ (s.touch 0) := by
  simp only [moveCode,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,d⟩,_⟩ := ok
  exact Storage.join (Storage.join (prepare a p)
    (Storage.Path.ofPure (projectPath b le fits (by simp)))) (Storage.Path.ofPure (compareAmount d bad))

end FormalEVM.Proof.Inventory.Complement
