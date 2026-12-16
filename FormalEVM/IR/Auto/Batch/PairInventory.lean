import FormalEVM.IR.Auto.Batch.PairReserve
import FormalEVM.IR.Auto.Batch.RoleInventory

/-! Settlement of the first deposit in a pool using a pre-issued LP token.
The totalSupply reply equals the physical LP balance at entry. Proving that
the reply represents the total in circulation is a separate provider law. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution Timed Timed.Calls

def InventoryResult (x y lp supply : σ → Nat) (s : σ) (f : World.Frame)
    (tr : Transcript) (b : σ) (X Y Z : World.Address) (bx byY bz : Nat)
    (opening closing : State) : Prop :=
  InventoryFlow x y lp supply s f tr b ∧
    tr[1]? = some (⟨Z.val,TokenPeer.interface .totalSupply,[]⟩,
      .returned [value bz opening Z f.owner.val]) ∧
    ReserveChange .add (Surface.word f 0) bx X f opening closing ∧
    ReserveChange .add (Surface.word f 1) byY Y f opening closing ∧
    ReserveChange .remove (Surface.word f 0) bz Z f opening closing

variable {σ : Type} {x y lp supply : σ → Nat} {s b : σ}
  {f : World.Frame} {tr : Transcript} {X Y Z : World.Address} {bx byY bz : Nat}
  {opening closing : State}

theorem inventoryUsed (rule : InventoryFlow x y lp supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) (hz : lp s = Z.val) :
    Used X tr ∧ Used Y tr ∧ Used Z tr := by
  obtain ⟨_,_,shape,_⟩ := rule
  simp [Used,shape,hx,hy,hz,Sends.ack]

theorem inventoryResult (rule : InventoryFlow x y lp supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) (hz : lp s = Z.val)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) (user : f.sender ≠ f.owner)
    (left : Recorded bx opening closing f.owner X tr)
    (right : Recorded byY opening closing f.owner Y tr)
    (third : Recorded bz opening closing f.owner Z tr) :
    InventoryResult x y lp supply s f tr b X Y Z bx byY bz opening closing := by
  refine ⟨rule,?_⟩
  obtain ⟨stock,reported,shape,rfl,_⟩ := rule
  have legs : ∀ e ∈ tr, Leg e := by simp [shape,Leg.read,Leg.supply,Leg.take,Leg.pay]
  have px := left legs f.owner
  have py := right legs f.owner
  have pz := third legs f.owner
  have ux := left legs f.sender
  have uy := right legs f.sender
  have uz := third legs f.sender
  generalize Surface.word f 0 = ax, Surface.word f 1 = ay at shape ⊢
  as_aux_lemma =>
    normalize_balances [shape,hx,hy,hz,xy,xy.symm,xz,xz.symm,yz,yz.symm,user,user.symm]
      at px, py, pz, ux, uy, uz
    refine ⟨?_,⟨px,debit ux⟩,⟨py,debit uy⟩,⟨debit pz.2,uz⟩⟩
    rw [shape,hz,pz.1]
    rfl

end FormalEVM.IR.Auto.Batch.Asset
