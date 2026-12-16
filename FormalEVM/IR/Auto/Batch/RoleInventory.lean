import FormalEVM.IR.Auto.Batch.RoleLiquidity

/-! Initial liquidity with pre-issued shares held by the pool. A successful
step compares two replies. It makes no assumption about how the external
token computes its reported total supply. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM DSL.Fixed FrameProof

def InventoryFlow (x y lp supply : σ → Nat) (s : σ) (f : World.Frame)
    (tr : Transcript) (b : σ) : Prop :=
  let ax := Surface.word f 0
  let ay := Surface.word f 1
  let pool := f.owner.val
  let user := f.sender.val
  ∃ inventory reported,
    tr = [(⟨lp s,TokenPeer.interface .balanceOf,[pool]⟩,.returned [inventory]),
          (⟨lp s,TokenPeer.interface .totalSupply,[]⟩,.returned [reported]),
          Sends.ack ⟨x s,TokenPeer.interface .transferFrom,[user,pool,ax]⟩,
          Sends.ack ⟨y s,TokenPeer.interface .transferFrom,[user,pool,ay]⟩,
          Sends.ack ⟨lp s,TokenPeer.interface .transfer,[user,ax]⟩] ∧
      inventory = reported ∧ supply s = 0 ∧ 0 < ax ∧ 0 < ay ∧ supply b = ax

def InventoryRule (d : Endpoint σ) (x y lp supply : σ → Nat) :=
  ∀ s j f tr r, Dialogue.Shape (Remote.program d s j f) tr r →
    InventoryFlow x y lp supply s f tr r.state

macro "verify_inventory " table:ident : tactic =>
  `(tactic| (
    intro a j f tr r
    rw [Dialogue.Shape.describe]
    describe_selected [$table]
    intro h
    unpack_dialogue h as req
    subst r
    unfold InventoryFlow
    simp only [Nat.zero_add,Nat.reduceAdd,Surface.message] at *
    generalize Surface.word f 0 = x, Surface.word f 1 = y at *
    refine ⟨_,_,req,?_,?_,?_,?_,?_⟩
    · first | with_reducible assumption | symm; with_reducible assumption
    · with_reducible assumption
    · with_reducible assumption
    · with_reducible assumption
    · first | rfl | simp_all only [Nat.zero_add]))

end FormalEVM.IR.Auto.Batch.Timed
