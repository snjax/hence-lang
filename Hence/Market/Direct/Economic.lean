import Hence.Market.Layout
import Hence.Market.Direct.Plan
import Hence.World.GateWrites

namespace Hence.Market.Direct
open EVM World.Execution DSL.Exchange DSL.Exchange.Full.Trade
set_option maxRecDepth 48000
set_option maxHeartbeats 900000

variable (d : Snapshot) (to : Nat)

theorem limitEther (min : Nat) :
    Reaches d ⟨2219,[min,to],[]⟩ ⟨2228,[min,to],[]⟩
      (decide (0 < min ∧ 0 < d.input.value)) 28 := by
  apply Reaches.guarded (by simp)
  walk dest,dup1,iszero,value,iszero,lor,push1 63,branch
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,decide_eq_true_eq,Nat.ne_zero_iff_zero_lt,
    and_comm]
  exact .refl _

theorem timeEther :
    Reaches d ⟨2207,[to],[]⟩ ⟨2219,[arg d 4,to],[]⟩
      (decide (d.time ≤ arg d 36)) 31 25 := by
  have h : Reaches d ⟨2207,[to],[]⟩ ⟨2216,[to],[]⟩
      (decide (d.time ≤ arg d 36)) 25 := by
    apply Reaches.guarded (by simp)
    walk dest,push1 36,arg,timestamp,gt,push1 63,branch
    simp only [Proof.flag_zero,decide_eq_true_eq,gt_iff_lt,Nat.not_lt]
    exact .refl _
  have k : ReadPath code d ⟨2216,[to],[]⟩ 6 ⟨2219,[arg d 4,to],[]⟩ := by
    walk push1 4,arg
    exact .refl _
  exact h.extend k

section
attribute [local irreducible] arg Reaches

theorem ethInput :
    Reaches d ⟨2207,[to],[]⟩ ⟨2228,[arg d 4,to],[]⟩
      (decide (d.time ≤ arg d 36 ∧ 0 < arg d 4 ∧ 0 < d.input.value)) 59 (if decide (d.time ≤ arg d 36) then 59 else 25) := by
  rw [Bool.decide_and]
  have h := limitEther d to (arg d 4)
  have p := (timeEther d to).thenDo (z:=⟨2228,[arg d 4,to],[]⟩) rfl h
  exact p

end

theorem ethOutput :
    Reaches d ⟨2274,[to],[]⟩ ⟨2291,[to],[]⟩
      (decide (d.time ≤ arg d 36 ∧ 0 < arg d 4 ∧ 0 < d.input.value)) 45 := by
  apply Reaches.guarded (by simp)
  walk dest,push1 36,arg,timestamp,gt,push1 4,arg,iszero,lor,value,iszero,lor,push1 63,branch
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,decide_eq_true_eq,Nat.ne_zero_iff_zero_lt,
    gt_iff_lt,Nat.not_lt,arg,and_assoc,and_comm]
  exact .refl _

theorem tokenInput :
    Reaches d ⟨2416,[to],[]⟩ ⟨2435,[to],[]⟩
      (decide (d.time ≤ arg d 68 ∧ 0 < arg d 4 ∧ 0 < arg d 36)) 49 := by
  apply Reaches.guarded (by simp)
  walk dest,push1 68,arg,timestamp,gt,push1 4,arg,iszero,lor,push1 36,arg,iszero,lor,push1 63,branch
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,decide_eq_true_eq,Nat.ne_zero_iff_zero_lt,
    gt_iff_lt,Nat.not_lt,arg,and_assoc,and_comm,and_left_comm]
  exact .refl _

theorem tokenOutput :
    Reaches d ⟨Layout.tokenOutput,[to],[]⟩ ⟨Layout.acquireTO,[to],[]⟩
      (decide (d.time ≤ arg d 68 ∧ 0 < arg d 4)) 37 := by
  apply Reaches.guarded (by simp)
  walk dest,push1 68,arg,timestamp,gt,push1 4,arg,iszero,lor,push1 63,branch
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,decide_eq_true_eq,Nat.ne_zero_iff_zero_lt,
    gt_iff_lt,Nat.not_lt,arg,and_comm]
  exact .refl _

theorem receive (sig : Nat) :
    Reaches d ⟨2198,[sig],[]⟩ ⟨2228,[1,d.caller],[]⟩ (decide (0 < d.input.value)) 47 := by
  have h : ReadPath code d ⟨2198,[sig],[]⟩ 19 ⟨2219,[1,d.caller],[]⟩ := by
    walk dest,pop,caller,push1 1,push2 2219,jump
    exact .refl _
  simpa only [Bool.true_and,Bool.decide_and,Nat.zero_lt_one,decide_true] using! (Reaches.arrived h).thenDo rfl (limitEther d d.caller 1)

end Hence.Market.Direct
