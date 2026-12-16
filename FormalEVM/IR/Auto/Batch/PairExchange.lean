import FormalEVM.IR.Auto.Batch.PairAudit

/-! Actual payment at the provider storage offsets. The maximum payout
is specified by a feasible interval independently of the pricing program. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory

def ExchangeResult (fee scale : Nat) (f : World.Frame) (X Y : World.Address)
    (bx byY : Nat) (opening closing : State) :=
  f.sender ≠ f.owner ∧
  let n := Surface.word f 0
  let minimum := Surface.word f 1
  let user := f.sender.val
  let pool := f.owner.val
  let xin := value bx opening X
  let xout := value bx closing X
  let yin := value byY opening Y
  let yout := value byY closing Y
  ∃ paid, 0 < paid ∧ minimum ≤ paid ∧
    xout user + n = xin user ∧ yout user = yin user + paid ∧
    xout pool = xin pool + n ∧ yout pool + paid = yin pool ∧
    DSL.Checked.ProductBound (xin pool) (yin pool) n paid (xout pool) (yout pool) fee scale

theorem exchangeResult {x y : σ → Nat} {fee scale : Nat} {s b : σ} {f : World.Frame}
    {tr : Transcript} {X Y : World.Address} {bx byY : Nat} {opening closing : State}
    (rule : ExchangeFlow x y fee scale s f tr b)
    (hx : x s = X.val) (hy : y s = Y.val) (separate : X ≠ Y)
    (left : Recorded bx opening closing f.owner X tr)
    (right : Recorded byY opening closing f.owner Y tr) :
    ExchangeResult fee scale f X Y bx byY opening closing := by
  obtain ⟨first,reserve,last,paid,shape,_,positive,minimum,_,gain,bound⟩ := rule
  rw [hx,hy] at shape
  have legs : ∀ e ∈ tr, Leg e := by
    rw [shape]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨.read ..,.read ..,.take ..,.read ..,.pay ..,trivial⟩
  let balances := fun j t => value (if t = X then bx else byY) j t
  obtain ⟨other,⟨start,expected,deposit⟩,⟨reserveEq,enough,remaining⟩,spent,payout⟩ :=
    measuredExchange (before := balances opening) (after := balances closing)
      separate (fun who _ => by simpa only [balances,ite_true] using left legs who)
        (fun who _ => by simpa only [balances,Ne.symm separate,ite_false] using right legs who)
      shape gain positive
  simp only [balances,ite_true,Ne.symm separate,ite_false] at start expected deposit reserveEq enough remaining spent payout
  rw [start,expected,reserveEq,Nat.add_sub_cancel_left,← remaining] at bound
  unfold ExchangeResult
  dsimp only
  exact ⟨other,paid,positive,minimum,by rw [spent.2,Nat.sub_add_cancel spent.1],payout,
    deposit,by rw [remaining,Nat.sub_add_cancel enough],by rw [deposit]; exact bound⟩

end FormalEVM.IR.Auto.Batch.Asset
