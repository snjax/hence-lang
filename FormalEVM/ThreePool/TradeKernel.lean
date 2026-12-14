import FormalEVM.ThreePool.Math.Chain
import FormalEVM.ThreePool.ChainHints

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof IR.Checked DSL.ThreePool.Math Math.Quote
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

def tradeArgs : List Nat → Option Nat
  | [x,y,z,a,i,j,dx] => amount false ⟨x,y,z⟩ a i j dx
  | _ => none

def tradeDomain : List Nat → Prop
  | [_,_,_,_,i,j,_] => valid i j
  | _ => False

theorem tradeChecked : beforeFee.check code reject beforeFeePC = true := by
  verify_regions destinations from regionStart using beforeFee, beforeFeePC, Chain.check, Kernel.check,
    label,finish,invariantD,solveY,Math.invariantKernel,Math.reserveKernel

theorem tradeFormula (x y z a i j dx : Nat) (h : valid i j) :
    beforeFee.eval (amount false ⟨x,y,z⟩ a i j dx) [x,y,z,a,i,j,dx] 40 := by
  replay_chain [beforeFee,invariantD,solveY,Math.invariantKernel,Math.reserveKernel]
  match_amount h using [rawDiv,payout]

def tradeKernel : Kernel :=
  beforeFee.kernel code beforeFeePC reject 7 40 tradeArgs tradeDomain
    (by rw [destinations]; decide +kernel) tradeChecked (by
      intro args len _ h
      rcases args with _|⟨x,_|⟨y,_|⟨z,_|⟨a,_|⟨i,_|⟨j,_|⟨dx,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try (simp at len; done)
      exact tradeFormula x y z a i j dx h)

end FormalEVM.ThreePool
