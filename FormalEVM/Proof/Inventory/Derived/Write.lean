import FormalEVM.Proof.Inventory.Derived.Check
import FormalEVM.Proof.Inventory.Complement.Write

namespace FormalEVM.Proof.Inventory.Derived
open EVM IR.Region
open _root_.FormalEVM.Proof.Inventory.Complement (project changed arithmetic singleWrite)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def updated (s : Storage.State) (e : Storage.Env) (k : Nat) (ks : List Nat) (other : Bool) (n : Nat) :=
  (touched ks (s.touch k)).store e k (changed other (s.current k) n)

def writeBudget (s : Storage.State) (e : Storage.Env) (paid total k : Nat)
    (ks : List Nat) (other : Bool) (n : Nat) : Budget :=
  let base := questionFee s paid total k ks other + (3+fmt.fee k)
  let fee := price (touched ks (s.touch k)) e k (changed other (s.current k) n)
  ⟨base + fee,base + max 2301 fee⟩

def response (s : Storage.State) (e : Storage.Env) (paid total k : Nat)
    (ks : List Nat) (other : Bool) (n gas : Nat) : Storage.Outcome :=
  let b := writeBudget s e paid total k ks other n
  if n ≤ available s total k ks other then
    if e.static then (.exception,s)
    else if gas < b.need then (.exception,s)
    else (.done false [] (gas-b.spent),updated s e k ks other n)
  else denied s (questionFee s paid total k ks other + 5) gas

variable {c : Bytes} {i : Input} {pc dest total k x paid n : Nat} {ks : List Nat} {other : Bool}
  {s : Storage.State} {e : Storage.Env}

theorem affordable : (writeBudget s e paid total k ks other n).spent ≤
    (writeBudget s e paid total k ks other n).need := Nat.add_le_add_left (Nat.le_max_right _ _) _

theorem execute (ok : moveCode c pc dest total k ks other = true) (bad : reject c dest = true)
    (le : s.current k + sum s ks ≤ total) (fits : total < modulus)
    (simple : other = false → ks = []) (p : Path c i {} paid ⟨pc,[x],[]⟩) (gas : Nat) :
    Storage.run c i e gas s = response s e paid total k ks other (amount i) gas := by
  have probe := inquire (e := e) ok bad le fits p
  dsimp only [response]
  by_cases funded : amount i ≤ available s total k ks other
  · rw [ite_eq_left funded] at probe ⊢
    have enough : amount i ≤ project total other (s.current k) := by
      cases other
      · rw [simple rfl] at funded
        exact funded
      · change amount i ≤ total - (s.current k + sum s ks) at funded
        change amount i ≤ total - s.current k
        omega
    let q := branchPC pc k total ks other+4
    have arm : sees c q [.op (if other then 1 else 3),.lit (fmt.slot k) k,.op 0x55,.op 0] = true :=
      (Bool.and_eq_true_iff.mp ok).2
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at arm
    obtain ⟨a,⟨b,arg⟩,w,z,_⟩ := arm
    have compute : Path c i ⟨q,[s.current k,amount i,x],[]⟩ 3
        ⟨q+1,[changed other (s.current k) (amount i),x],[]⟩ := by
      refine Path.first (arithmetic a (by omega) fits enough) (by simp) (.refl _)
    have pre := compute.trans (fmt.pushSlot (k := k) b arg (by simp))
    have before := Storage.join probe (Storage.Path.ofPure pre)
    cases mode : e.static
    · have stop : step c i ⟨q+2+fmt.slot k+1,[x],[]⟩ = .halt 0 false [] := by simp only [step,z]
      exact singleWrite before (store w mode (by simp)) stop gas
    · exact Storage.fail before (violation w mode) gas
  · rw [ite_eq_right funded] at probe ⊢
    exact abort bad (by simp) probe gas

end FormalEVM.Proof.Inventory.Derived
