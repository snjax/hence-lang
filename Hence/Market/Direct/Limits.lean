import Hence.Market.Layout
import Hence.Market.Direct.Price

namespace Hence.Market.Direct
open EVM World.Execution DSL.Exchange.Full.Trade
set_option maxRecDepth 48000
set_option maxHeartbeats 880000

variable (d : Snapshot) (m : Bytes) (result to : Nat)

private def payPC := if payoutStrict then 2268 else 2267

theorem etherInput (limit : Nat) :
    Reaches d ⟨2260,[result,limit,to],m⟩
      ⟨2358,[result,d.input.value,result,to],m⟩ (decide (payoutOK limit result)) 42 payoutFailure := by
  have check : Reaches d ⟨2260,[result,limit,to],m⟩
      ⟨payPC,[result,to],m⟩ (decide (payoutOK limit result)) payoutFailure := by
    apply Reaches.guarded (by simp)
    first
    | walk dest,swap,dup2,lt,push1 63,branch
      simp only [Proof.flag_zero,Nat.not_lt,decide_eq_true_eq]
    | walk dest,swap,dup2,gt,iszero,push1 63,branch
      simp only [Proof.flag_zero,gt_iff_lt,Nat.not_lt,Nat.not_le,decide_eq_true_eq]
    exact .refl _
  have path : ReadPath code d ⟨payPC,[result,to],m⟩ (42-payoutFailure)
      ⟨2358,[result,d.input.value,result,to],m⟩ := by
    first
    | walk dup1,value,swap,push2 2358,jump
    | walk value,dup2,push2 2358,jump
    exact .refl _
  exact check.extend path

theorem etherOutput :
    Reaches d ⟨2325,[result,to],m⟩ ⟨2332,[result,to],m⟩
      (decide (result ≤ d.input.value)) 22 := by
  apply Reaches.guarded (by simp)
  walk dest,dup1,value,lt,push1 63,branch
  simp only [Proof.flag_zero,Nat.not_lt,decide_eq_true_eq]
  exact .refl _

theorem wantsRefund (enough : result ≤ d.input.value) :
    ReadPath code d ⟨2332,[result,to],m⟩ 21
      ⟨if 0 < d.input.value - result then 2339 else 2353,[result,to],m⟩ := by
  walk dup1,value,eq,push2 2353,branch
  simp only [Proof.flag_zero,show d.input.value ≠ result ↔ 0 < d.input.value - result by omega]
  exact .refl _

theorem refundCall (paid : result ≤ d.input.value) (fits : d.input.value < modulus) :
    ReadPath code d ⟨2339,[result,to],m⟩ 20
      ⟨2348,[0,d.caller,d.input.value-result,0,0,0,0,result,to],m⟩ := by
  walk zero,zero,zero,zero,dup5,value,sub,caller,zero
  rw [subtract fits paid]
  exact .refl _

theorem deliver :
    ReadPath code d ⟨2353,[result,to],m⟩ 10 ⟨2358,[arg d 4,result,result,to],m⟩ := by
  walk dest,dup1,push1 4,arg
  exact .refl _

theorem sendTokens (sold bought : Nat) :
    ReadPath code d ⟨2358,[bought,sold,result,to],m⟩ 21
      ⟨1369,[bought,to,2368,bought,sold,result,to],m⟩ := by
  walk dest,push2 2368,dup5,dup3,push2 1369,jump
  exact .refl _

section
attribute [local irreducible] arg Reaches

theorem tokensIn :
    Reaches d ⟨Layout.tiPrice,[result,to],m⟩ ⟨Layout.payEth,[arg d 4,result,result,to],m⟩
      (decide (saleOK .input (arg d 36) result)) (saleCost .input) (saleFailure .input) := by
  have check : Reaches d ⟨Layout.tiPrice,[result,to],m⟩ ⟨Layout.tiChecked,[result,to],m⟩
      (decide (saleOK .input (arg d 36) result)) (saleFailure .input) := by
    refine Reaches.guarded (xs:=[result,to]) (by simp) ?_
    first
    | walk dest,dup1,push1 36,arg,gt,push1 63,branch
      simp only [arg,Proof.flag_zero,gt_iff_lt,Nat.not_lt,decide_eq_true_eq]
    | walk dest,dup1,push1 36,arg,lt,iszero,push1 63,branch
      simp only [arg,Proof.flag_zero,Nat.not_lt,Nat.not_le,decide_eq_true_eq]
    exact .refl _
  have path : ReadPath code d ⟨Layout.tiChecked,[result,to],m⟩ 20
      ⟨Layout.payEth,[arg d 4,result,result,to],m⟩ := by
    unfold arg
    walk dup1,push1 4,arg,push2 Layout.payEth,jump
    exact .refl _
  exact check.extend path

theorem tokensOut :
    Reaches d ⟨Layout.toPrice,[result,to],m⟩ ⟨Layout.payEth,[result,arg d 4,result,to],m⟩
      (decide (saleOK .output result (arg d 36))) (saleCost .output) (saleFailure .output) := by
  have check : Reaches d ⟨Layout.toPrice,[result,to],m⟩ ⟨Layout.toChecked,[result,to],m⟩
      (decide (saleOK .output result (arg d 36))) (saleFailure .output) := by
    refine Reaches.guarded (xs:=[result,to]) (by simp) ?_
    first
    | walk dest,dup1,push1 36,arg,lt,push1 63,branch
      simp only [arg,Proof.flag_zero,Nat.not_lt,decide_eq_true_eq]
    | walk dest,dup1,push1 36,arg,gt,iszero,push1 63,branch
      simp only [arg,Proof.flag_zero,gt_iff_lt,Nat.not_lt,Nat.not_le,decide_eq_true_eq]
    exact .refl _
  have path : ReadPath code d ⟨Layout.toChecked,[result,to],m⟩ 12
      ⟨Layout.payEth,[result,arg d 4,result,to],m⟩ := by
    unfold arg
    walk dup1,push1 4,arg,swap
    exact .refl _
  exact check.extend path

end

theorem sendEther (sold bought : Nat) :
    ReadPath code d ⟨Layout.payEth,[sold,bought,result,to],m⟩ 17
      ⟨Layout.sendEth,[0,to,bought,0,0,0,0,sold,bought,result,to],m⟩ := by
  walk dest,zero,zero,zero,zero,dup6,dup9,zero
  exact .refl _

theorem takeTokens (sold bought : Nat) :
    ReadPath code d ⟨Layout.sendEthDone,[sold,bought,result,to],m⟩ 17
      ⟨1395,[sold,Layout.ethPaid,sold,bought,result,to],m⟩ := by
  walk push2 Layout.ethPaid,dup2,push2 1395,jump
  exact .refl _

end Hence.Market.Direct
