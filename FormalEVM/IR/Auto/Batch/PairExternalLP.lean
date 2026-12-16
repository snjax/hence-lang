import FormalEVM.IR.Auto.Batch.PairReserve

/-! A pre-issued LP token moves in the opposite direction to both reserves.
The three storage projections are independent of each other. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution Timed Timed.Calls

def LiquidityResult (side : LiquiditySide) (x y lp supply : σ → Nat)
    (s : σ) (f : World.Frame) (tr : Transcript) (b : σ)
    (X Y Z : World.Address) (bx byY bz : Nat) (opening closing : State) : Prop :=
  let n := Surface.word f 0
  LiquidityFlow side x y lp supply s f tr b ∧
    ∃ ax ay,
      LiquidityTerms side n (Surface.word f 1) (Surface.word f 2) ax ay (supply s) (supply b) ∧
      LiquidityRounded side (n * value bx opening X f.owner.val) (supply s) ax ∧
      LiquidityRounded side (n * value byY opening Y f.owner.val) (supply s) ay ∧
      ReserveChange side ax bx X f opening closing ∧
      ReserveChange side ay byY Y f opening closing ∧
      ReserveChange (match side with | .add => .remove | .remove => .add) n bz Z f opening closing

variable {σ : Type} {side : LiquiditySide} {x y lp supply : σ → Nat} {s b : σ}
  {f : World.Frame} {tr : Transcript} {X Y Z : World.Address} {bx byY bz : Nat}
  {opening closing : State}

theorem liquidityUsed (rule : LiquidityFlow side x y lp supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) (hz : lp s = Z.val) :
    Used X tr ∧ Used Y tr ∧ Used Z tr := by
  obtain ⟨_,_,_,_,shape,_⟩ := rule
  cases side <;> simp [Used,shape,hx,hy,hz,Sends.ack]

theorem liquidityResult (rule : LiquidityFlow side x y lp supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) (hz : lp s = Z.val)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) (user : f.sender ≠ f.owner)
    (left : Recorded bx opening closing f.owner X tr)
    (right : Recorded byY opening closing f.owner Y tr)
    (third : Recorded bz opening closing f.owner Z tr) :
    LiquidityResult side x y lp supply s f tr b X Y Z bx byY bz opening closing := by
  refine ⟨rule,?_⟩
  obtain ⟨rx,ry,ax,ay,shape,_,_,terms,roundX,roundY⟩ := rule
  have legs : ∀ e ∈ tr, Leg e := by cases side <;> simp [shape,Leg.read,Leg.take,Leg.pay]
  have px := left legs f.owner
  have py := right legs f.owner
  have pz := third legs f.owner
  have ux := left legs f.sender
  have uy := right legs f.sender
  have uz := third legs f.sender
  refine ⟨ax,ay,terms,?_⟩
  -- Keep calldata decoding outside the normalized proof of the six balance equations.
  generalize Surface.word f 0 = n at shape roundX roundY ⊢
  as_aux_lemma =>
    cases side <;>
      normalize_balances [shape,hx,hy,hz,xy,xy.symm,xz,xz.symm,yz,yz.symm,user,user.symm]
        at px, py, pz, ux, uy, uz
    all_goals rw [px.1] at roundX; rw [py.1] at roundY
    · exact ⟨roundX,roundY,⟨px.2,debit ux⟩,⟨py.2,debit uy⟩,⟨debit pz,uz⟩⟩
    · exact ⟨roundX,roundY,⟨debit px.2,ux⟩,⟨debit py.2,uy⟩,⟨pz,debit uz⟩⟩

end FormalEVM.IR.Auto.Batch.Asset
