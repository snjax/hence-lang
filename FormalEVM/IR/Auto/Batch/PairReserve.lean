import FormalEVM.IR.Auto.Batch.PairAudit

/-! Specialize the ordered token balance equations to successful liquidity
steps. Both assets may have different layouts and nonzero opening reserves. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution Timed Timed.Calls

/-- Equalities in Nat express the full debit, including at the boundary. -/
def ReserveChange (side : LiquiditySide) (amount base : Nat) (token : World.Address)
    (f : World.Frame) (opening closing : State) : Prop :=
  let pool := f.owner.val
  let user := f.sender.val
  let before := value base opening token
  let after := value base closing token
  match side with
  | .add => after pool = before pool + amount ∧ after user + amount = before user
  | .remove => after pool + amount = before pool ∧ after user = before user + amount

def SeedResult (x y : σ → Nat) (book : σ → Nat → Nat) (supply : σ → Nat)
    (s : σ) (f : World.Frame) (tr : Transcript) (b : σ)
    (X Y : World.Address) (bx byY : Nat) (opening closing : State) : Prop :=
  SeedFlow x y book supply s f tr b ∧
    ReserveChange .add (Surface.word f 0) bx X f opening closing ∧
    ReserveChange .add (Surface.word f 1) byY Y f opening closing

def SharesResult (side : LiquiditySide) (x y : σ → Nat) (book : σ → Nat → Nat)
    (supply : σ → Nat) (s : σ) (f : World.Frame) (tr : Transcript) (b : σ)
    (X Y : World.Address) (bx byY : Nat) (opening closing : State) : Prop :=
  let n := Surface.word f 0
  SharesFlow side x y book supply s f tr b ∧
    ∃ ax ay,
      LiquidityTerms side n (Surface.word f 1) (Surface.word f 2) ax ay (supply s) (supply b) ∧
      LiquidityRounded side (n * value bx opening X f.owner.val) (supply s) ax ∧
      LiquidityRounded side (n * value byY opening Y f.owner.val) (supply s) ay ∧
      ReserveChange side ax bx X f opening closing ∧
      ReserveChange side ay byY Y f opening closing

private theorem debit {a b amount : Nat} (h : amount ≤ a ∧ b = a - amount) :
    b + amount = a := by rw [h.2, Nat.sub_add_cancel h.1]

variable {σ : Type} {x y supply : σ → Nat} {book : σ → Nat → Nat} {s b : σ}
  {f : World.Frame} {tr : Transcript} {X Y : World.Address} {bx byY : Nat}
  {opening closing : State} {side : LiquiditySide}

theorem seedUsed (rule : SeedFlow x y book supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) : Used X tr ∧ Used Y tr := by
  simp [Used,rule.1,Sends.ack,hx,hy]

theorem sharesUsed (rule : SharesFlow side x y book supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) : Used X tr ∧ Used Y tr := by
  obtain ⟨_,_,_,_,shape,_⟩ := rule
  simp [Used,shape,hx,hy]

private theorem deposit {ax ay : Nat}
    (shape : tr = [Sends.ack ⟨X.val,TokenPeer.interface .transferFrom,[f.sender.val,f.owner.val,ax]⟩,
                   Sends.ack ⟨Y.val,TokenPeer.interface .transferFrom,[f.sender.val,f.owner.val,ay]⟩])
    (separate : X ≠ Y) (user : f.sender ≠ f.owner)
    (left : Recorded bx opening closing f.owner X tr)
    (right : Recorded byY opening closing f.owner Y tr) :
    ReserveChange .add ax bx X f opening closing ∧ ReserveChange .add ay byY Y f opening closing := by
  have legs : ∀ e ∈ tr, Leg e := by simp [shape,Leg.take]
  have px := left legs f.owner
  have py := right legs f.owner
  have ux := left legs f.sender
  have uy := right legs f.sender
  normalize_balances [shape,separate,separate.symm,user,user.symm] at px, py, ux, uy
  exact ⟨⟨px,debit ux⟩,⟨py,debit uy⟩⟩

theorem seedResult (rule : SeedFlow x y book supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) (separate : X ≠ Y) (user : f.sender ≠ f.owner)
    (left : Recorded bx opening closing f.owner X tr)
    (right : Recorded byY opening closing f.owner Y tr) :
    SeedResult x y book supply s f tr b X Y bx byY opening closing := by
  have shape := rule.1
  rw [hx,hy] at shape
  exact ⟨rule,deposit shape separate user left right⟩

theorem sharesResult (rule : SharesFlow side x y book supply s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) (separate : X ≠ Y) (user : f.sender ≠ f.owner)
    (left : Recorded bx opening closing f.owner X tr)
    (right : Recorded byY opening closing f.owner Y tr) :
    SharesResult side x y book supply s f tr b X Y bx byY opening closing := by
  refine ⟨rule,?_⟩
  obtain ⟨rx,ry,ax,ay,shape,_,_,terms,_,roundX,roundY⟩ := rule
  have legs : ∀ e ∈ tr, Leg e := by cases side <;> simp [shape,Leg.read,Leg.take,Leg.pay]
  have px := left legs f.owner
  have py := right legs f.owner
  have ux := left legs f.sender
  have uy := right legs f.sender
  refine ⟨ax,ay,terms,?_⟩
  cases side <;>
    normalize_balances [shape,hx,hy,separate,separate.symm,user,user.symm] at px, py, ux, uy
  all_goals rw [px.1] at roundX; rw [py.1] at roundY
  · exact ⟨roundX,roundY,⟨px.2,debit ux⟩,⟨py.2,debit uy⟩⟩
  · exact ⟨roundX,roundY,⟨debit px.2,ux⟩,⟨debit py.2,uy⟩⟩

end FormalEVM.IR.Auto.Batch.Asset
