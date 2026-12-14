import FormalEVM.Flash.Hook
import FormalEVM.Proof.Meter

namespace FormalEVM.Flash.Loan
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

open EVM
open Storage (Meter)

def topic := keccak "Settled(address,uint256,uint256)".toUTF8.toList

theorem binding : read 32 (code.drop 391) = topic := by decide +kernel

def event (owner borrower n : Nat) : Storage.Log :=
  ⟨owner,[topic,borrower],write 32 n ++ write 32 (fee n)⟩

def mem (n due b : Nat) := scratch [b,256,fee n,n,fee n,due]

def report (s : Storage.State) (log : Storage.Log) := {s with logs := s.logs ++ [log]}

def updated (s : Storage.State) (e : Storage.Env) (a n : Nat) :=
  report ((s.touch 0).store e 0 (s.current 0 + fee n)) (event e.self a n)

def loadCost (s : Storage.State) := 2 + Storage.sloadCost (s.warm 0) + 34

def meter (s : Storage.State) (e : Storage.Env) (n : Nat) :=
  let m := Meter.fixed (loadCost s + 2)
  (m.seq (.put (s.touch 0) e 0 (s.current 0 + fee n))).seq (.fixed (15 + 1637 + 4))

variable (i : Input) (e : Storage.Env) (s : Storage.State) (n due b : Nat)

theorem recorded (w : e.static = false) :
    Storage.Plain code i e ⟨387,[],mem n due b⟩ s (15 + 1637 + 4)
      ⟨430,[0,0],mem n due b⟩ (report s (event e.self (arg i 4) n)) := by
  let m := mem n due b
  have len : m.length = 192 := by simp [m,mem]
  have h := Block.settled i e s m
  rw [binding] at h
  refine Storage.join (Storage.join h (Storage.one (g := 1637) (b := ⟨428,[],m⟩)
    (t := report s (event e.self (arg i 4) n)) ?_ (by simp))) (Block.unlock i e _ m)
  change Storage.extra 0xa2 e ⟨427,[96,64,topic,arg i 4],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

theorem addFees (word : n < modulus) :
    let value := (fee n + s.current 0) % modulus
    Storage.Plain code i e ⟨372,[],mem n due b⟩ s (loadCost s)
      ⟨if s.current 0 > value then 72 else 385,[value],mem n due b⟩ (s.touch 0) :=
  Storage.join (Storage.join (Block.key i e s _) (Storage.loadStep rfl (by simp)))
    (Block.fees i e _ _ _ _ _ _ (feeWord word))

theorem overflow (word : n < modulus) (high : ¬ s.current 0 + fee n < modulus) :
    Storage.Plain code i e ⟨372,[],mem n due b⟩ s (loadCost s)
      ⟨72,[(fee n + s.current 0) % modulus],mem n due b⟩ (s.touch 0) := by
  have bad : s.current 0 > (fee n + s.current 0) % modulus := by
    have h := feeWord word
    rw [Nat.mod_eq_sub_mod (by omega : modulus ≤ fee n + s.current 0)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have h := addFees i e s n due b word
  dsimp only at h
  rw [ite_eq_left bad] at h
  exact h

theorem commit (w : e.static = false) (word : n < modulus)
    (low : s.current 0 + fee n < modulus) :
    Storage.Measured code i e ⟨372,[],mem n due b⟩ s (meter s e n)
      ⟨430,[0,0],mem n due b⟩ (updated s e (arg i 4) n) := by
  let m := mem n due b
  have h := addFees i e s n due b word
  dsimp only at h
  rw [Nat.add_comm (fee n),Nat.mod_eq_of_lt low,ite_eq_right (by omega)] at h
  have h' := Storage.join h (Block.save i e _ _ m)
  exact (h'.trans (Storage.writeStep rfl w (by simp))).trans (recorded i e _ n due b w)

theorem paid : step code i ⟨435,[128,32],mem n due b⟩ = .halt 0 false (write 32 (fee n)) := by
  have paid : 128 + 32 ≤ (mem n due b).length := by simp [mem]
  change Action.halt (expand (mem n due b) 128 32) false (slice (mem n due b) 128 32) = _
  rw [paidMemory paid]; rfl

def errorBytes (b due : Nat) := write 4 (methodID "Underpaid(uint256,uint256)") ++
  (write 32 b ++ write 32 due)

theorem underpaid :
    step code i ⟨454,[124,68],scratch [b,256,fee n,read 4 (code.drop 443),b,due]⟩ =
      .halt 0 true (errorBytes b due) := by
  have selector : read 4 (code.drop 443) = methodID "Underpaid(uint256,uint256)" := by decide +kernel
  rw [selector]
  let m := scratch [b,256,fee n,methodID "Underpaid(uint256,uint256)",b,due]
  have paid : 124 + 68 ≤ m.length := by simp [m]
  change Action.halt (expand m 124 68) true (slice m 124 68) = _
  rw [paidMemory paid]; rfl

end FormalEVM.Flash.Loan
