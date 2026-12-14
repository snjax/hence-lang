import FormalEVM.Market.Liquidity.Admission
import FormalEVM.DSL.Exchange.Liquidity.Guard

namespace FormalEVM.Market.Liquidity
open EVM
open Token (arg)
open DSL.Exchange.Full.Liquidity (addActive removeActive)

variable {s : Storage.State} {live : LP.Scope} {u : DSL.State} {i : Input} {a : DSL.Ambient}

/-- A successful checkpoint stops *at* the transient write sequence and a
    failed one *at* the common reject label, before any observable action. -/
structure Classified (t : Checkpoint) (s : Storage.State) (active : Bool) (hit : Frame) : Prop where
  current : t.ledger.current = s.current
  room : t.cpu.stack.length ≤ 1
  granted : active = true → t.cpu = hit
  denied : active = false → t.cpu.pc = 63

def depositHit (shares : Nat) : Frame :=
  if shares = 0 then ⟨1555,[],[]⟩ else ⟨1608,[shares],[]⟩

theorem addClass (rep : Exchange.Represents live s u) (value : i.value = a.value) :
    Classified (addCheck s i a.timestamp) s
      (decide (100 ≤ i.data.length) && addActive a u (arg i 4) (arg i 36) (arg i 68))
      (depositHit (DSL.LP.supply u)) := by
  unfold addCheck
  by_cases timely : a.timestamp < arg i 68 ∧ 100 ≤ i.data.length
  · rw [ite_eq_left timely]
    simp only [fundedCheck,rep.lp.total,rep.token,rep.factory,value]
    by_cases fresh : DSL.LP.supply u = 0
    · simp only [fresh,↓reduceIte]
      by_cases ready : 0 < arg i 36 ∧ 10^9 ≤ a.value
      · rw [ite_eq_left ready]
        have paid : 0 < a.value := by have := ready.2; omega
        constructor
        · rfl
        · exact Nat.zero_le _
        · simp [depositHit,addActive,fresh,timely.1,timely.2,ready.1,ready.2,paid,and_comm]
        · simp [addActive,fresh,timely.1,timely.2,ready.1,ready.2,paid,and_comm]
      · rw [ite_eq_right ready]
        constructor
        · rfl
        · exact Nat.zero_le _
        · simp only [addActive,fresh,Nat.lt_irrefl,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq]
          intro yes
          exact (ready ⟨yes.2.2.1,yes.2.2.2.2.2.2⟩).elim
        · exact fun _ => rfl
    · rw [ite_eq_right fresh]
      have live := Nat.pos_of_ne_zero fresh
      constructor
      · rfl
      · exact Nat.le_refl _
      · simp [depositHit,addActive,timely.1,timely.2,live,fresh,and_comm,and_left_comm,and_assoc]; omega
      · simp [addActive,timely.1,timely.2,live,and_comm,and_left_comm,and_assoc]
  · rw [ite_eq_right timely]
    refine ⟨rfl,Nat.zero_le _,?_,fun _ => rfl⟩
    intro yes
    simp only [Bool.and_eq_true,addActive,decide_eq_true_eq] at yes
    exact (timely ⟨yes.2.1,yes.1⟩).elim

theorem removeClass (rep : Exchange.Represents live s u) (value : i.value = a.value)
    (basic : 132 ≤ i.data.length ∧ i.value = 0) :
    Classified (removeCheck s i a.timestamp) s
      (decide (132 ≤ i.data.length) &&
        removeActive a u (arg i 4) (arg i 36) (arg i 68) (arg i 100))
      ⟨1817,[DSL.LP.supply u],[]⟩ := by
  have free := value.symm.trans basic.2
  unfold removeCheck
  by_cases good : 0 < arg i 68 ∧ 0 < arg i 36 ∧ 0 < arg i 4 ∧ a.timestamp < arg i 100
  · rw [ite_eq_left good]
    constructor
    · rfl
    · exact Nat.le_refl _
    · simp [removeActive,free,basic.1,good.1,good.2.1,good.2.2.1,good.2.2.2,
        issuedCheck,rep.lp.total,Nat.pos_iff_ne_zero]
    · simp [removeActive,free,basic.1,good.1,good.2.1,good.2.2.1,good.2.2.2,
        issuedCheck,rep.lp.total,Nat.pos_iff_ne_zero]
  · rw [ite_eq_right good]
    refine ⟨rfl,Nat.zero_le _,?_,fun _ => rfl⟩
    intro yes
    simp only [Bool.and_eq_true,removeActive,decide_eq_true_eq] at yes
    exact (good ⟨yes.2.2.2.2.2.1,yes.2.2.2.2.1,yes.2.2.1,yes.2.2.2.1⟩).elim

end FormalEVM.Market.Liquidity
