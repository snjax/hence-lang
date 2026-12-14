import FormalEVM.Proof.Inventory.Derived.Sum
import FormalEVM.Proof.Inventory.Complement.Check

/- The first loaded key is always the only key written on success. Extra
   loads are needed only if the omitted coordinate is the funding source. -/
namespace FormalEVM.Proof.Inventory.Derived
open EVM IR.Region
open _root_.FormalEVM.Proof.Inventory.Complement (projectEnd projectCode projectPath projectFee project compareAmount)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def start (pc k : Nat) := fmt.probePC pc k + 2

def branchPC (pc k total : Nat) (ks : List Nat) (other : Bool) :=
  projectEnd (sumEnd (start pc k) ks) total other

def moveCode (c : Bytes) (pc dest total k : Nat) (ks : List Nat) (other : Bool) :=
  let q := branchPC pc k total ks other
  fmt.fetch c pc k && sees c (fmt.probePC pc k) [.op 0x81,.op 0x81] &&
    sumCode c (start pc k) ks && projectCode c (sumEnd (start pc k) ks) total other &&
    sees c q [.op 0x10,.lit 1 dest,.op 0x57] &&
    sees c (q+4) [.op (if other then 1 else 3),.lit (fmt.slot k) k,.op 0x55,.op 0]

def questionFee (s : Storage.State) (paid total k : Nat) (ks : List Nat) (other : Bool) :=
  paid + (6+fmt.fee k) + Storage.sloadCost (s.warm k) + 6 + sumFee (s.touch k) ks +
    projectFee total other + 16

def available (s : Storage.State) (total k : Nat) (ks : List Nat) (other : Bool) :=
  project total other (s.current k + sum s ks)

variable {c : Bytes} {i : Input} {pc dest total k x paid n v : Nat} {ks : List Nat} {other : Bool}
  {s : Storage.State} {e : Storage.Env}

private theorem duplicate (ok : sees c pc [.op 0x81,.op 0x81] = true) :
    Path c i ⟨pc,[v,n,x],[]⟩ 6 ⟨pc+2,[v,n,v,n,x],[]⟩ := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,b,_⟩ := ok
  refine Path.first (g := 3) (b := ⟨pc+1,[n,v,n,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]; rfl
  refine Path.first (g := 3) ?_ (by simp) (.refl _)
  simp only [step,b]; rfl

theorem inquire (ok : moveCode c pc dest total k ks other = true) (bad : reject c dest = true)
    (le : s.current k + sum s ks ≤ total) (fits : total < modulus)
    (p : Path c i {} paid ⟨pc,[x],[]⟩) :
    Storage.Plain c i e {} s (questionFee s paid total k ks other)
      ⟨if amount i ≤ available s total k ks other then branchPC pc k total ks other+4 else dest,
        [s.current k,amount i,x],[]⟩ (touched ks (s.touch k)) := by
  simp only [moveCode,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨op,dup⟩,adds⟩,proj⟩,cmp⟩,_⟩ := ok
  have fetch := Encoding.fetched (e := e) (s := s) (Storage.Path.ofPure p) op
  have pre := Storage.join fetch (Storage.Path.ofPure (duplicate dup))
  have accumulated := Storage.join pre (addSlots (v := s.current k) adds
    (Nat.lt_of_le_of_lt le fits) (by simp))
  exact Storage.join (Storage.join accumulated
    (Storage.Path.ofPure (projectPath proj le fits (by simp))))
    (Storage.Path.ofPure (compareAmount cmp bad))

end FormalEVM.Proof.Inventory.Derived
