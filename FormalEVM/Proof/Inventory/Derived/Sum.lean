import FormalEVM.Proof.Inventory.Derived.Core
import FormalEVM.Proof.Inventory.Complement.Code

/- Each extra SLOAD immediately contributes to an accumulator. The total
   bounds every prefix, even when some intermediate balances are zero. -/
namespace FormalEVM.Proof.Inventory.Derived
open EVM IR.Region
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

def fmt : Encoding := ⟨true,true⟩

def sumEnd : Nat → List Nat → Nat
  | pc, [] => pc
  | pc, k::ks => sumEnd (pc+1+fmt.slot k+2) ks

def sumCode (c : Bytes) : Nat → List Nat → Bool
  | _, [] => true
  | pc, k::ks => sees c pc [.lit (fmt.slot k) k,.op 0x54,.op 1] &&
    sumCode c (pc+1+fmt.slot k+2) ks

def sumFee : Storage.State → List Nat → Nat
  | _, [] => 0
  | s, k::ks => fmt.fee k + Storage.sloadCost (s.warm k) + 3 + sumFee (s.touch k) ks

variable {c : Bytes} {i : Input} {pc x v : Nat} {ks xs : List Nat}
  {s : Storage.State} {e : Storage.Env}

theorem addSlots (ok : sumCode c pc ks = true)
    (fits : v + sum s ks < modulus) (lim : xs.length ≤ 1022) :
    Storage.Plain c i e ⟨pc,v::xs,[]⟩ s (sumFee s ks)
      ⟨sumEnd pc ks,(v+sum s ks)::xs,[]⟩ (touched ks s) := by
  induction ks generalizing s v pc with
  | nil => exact Storage.Path.ofPure (.refl _)
  | cons k ks ih =>
    simp only [sumCode,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨op,arg⟩,read,add,_⟩,tail⟩ := ok
    change v + (s.current k + sum s ks) < modulus at fits
    have start := fmt.pushSlot (i := i) (xs := v::xs) (k := k) op arg (by simp; omega)
    let a := pc+1+fmt.slot k+1
    have plus : Path c i ⟨a,s.current k::v::xs,[]⟩ 3 ⟨a+1,(s.current k+v)::xs,[]⟩ := by
      refine Path.first (g := 3) ?_ (by simp; omega) (.refl _)
      simp only [step,a,add,Nat.mod_eq_of_lt (show s.current k+v < modulus by omega)]
    have next := ih (s := s.touch k) (v := s.current k+v) tail (by
      change s.current k+v+sum s ks < modulus
      omega)
    have eq : s.current k + v + sum (s.touch k) ks = v + sum s (k::ks) := by
      change s.current k+v+sum s ks = v + (s.current k+sum s ks)
      omega
    rw [eq] at next
    exact Storage.join (Storage.join
      (Storage.join (Storage.Path.ofPure start) (load read (by simp; omega)))
      (Storage.Path.ofPure plus)) next

def allEnd (pc : Nat) : List Nat → Nat
  | [] => pc+1
  | k::ks => sumEnd (pc+1+fmt.slot k+1) ks

def allCode (c : Bytes) (pc : Nat) : List Nat → Bool
  | [] => sees c pc [.op 0x5f]
  | k::ks => sees c pc [.lit (fmt.slot k) k,.op 0x54] && sumCode c (pc+1+fmt.slot k+1) ks

def allFee (s : Storage.State) : List Nat → Nat
  | [] => 2
  | k::ks => fmt.fee k + Storage.sloadCost (s.warm k) + sumFee (s.touch k) ks

theorem allSlots (ok : allCode c pc ks = true) (fits : sum s ks < modulus) :
    Storage.Plain c i e ⟨pc,[x],[]⟩ s (allFee s ks)
      ⟨allEnd pc ks,[sum s ks,x],[]⟩ (touched ks s) := by
  cases ks with
  | nil =>
    simp only [allCode,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    have zero : Path c i ⟨pc,[x],[]⟩ 2 ⟨pc+1,[0,x],[]⟩ := by
      refine Path.first (g := 2) ?_ (by simp) (.refl _)
      simp only [step,ok.1]
    exact Storage.Path.ofPure zero
  | cons k ks =>
    simp only [allCode,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨op,arg⟩,read,_⟩,tail⟩ := ok
    have start := fmt.pushSlot (i := i) (xs := [x]) (k := k) op arg (by simp)
    exact Storage.join (Storage.join (Storage.Path.ofPure start) (load read (by simp)))
      (addSlots (s := s.touch k) (v := s.current k) tail fits (by simp))

end FormalEVM.Proof.Inventory.Derived
