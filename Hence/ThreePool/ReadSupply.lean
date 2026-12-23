import Hence.IR.Auto.Batch.ReadLeafTotal
import Hence.ThreePool.ReadForecast

/-! Totality of the forecast on the LP token's accepted view requests.
The ledger can be any valid state obtained after a journal prefix. -/
namespace Hence.ThreePool.ReadForecast
open IR.Auto IR.Auto.Batch DSL.ThreePool DSL.Fixed
open ReadGas.Shares (peer)

variable {σ : Type} {token owner : World.Address} {ledger : DSL.State} {q : Request}

/-- The LP oracle covers exactly the requests recognized by the DSL decoder. -/
theorem shareStep_eq (valid : DSL.CurveLP.Valid ledger) :
    (MoveForecast.shares.step owner ledger q valid).isSome = (Tokens.decode q).isSome := by
  unfold MoveForecast.shares
  dsimp only
  split <;> simp_all

/-- The view headers of this profile are checked as a whole. The target
is checked by the reader, independently of the decoder. -/
theorem shareStep (valid : DSL.CurveLP.Valid ledger) (v : q.method.view = true)
    (called : q.method ∈ peer.headers) (accepted : q.method.accepts q.args = true) :
    (MoveForecast.shares.step owner ledger q valid).isSome = true := by
  rw [shareStep_eq]
  have views : peer.headers.filter Header.view = [Assets.totalSupply] := by decide +kernel
  have mem := List.mem_filter.mpr ⟨called,v⟩
  rw [views,List.mem_singleton] at mem
  obtain ⟨t,h,args⟩ := q
  change h = _ at mem
  subst h
  cases args with
  | cons _ _ => contradiction
  | nil =>
    let req : Request := ⟨t,Assets.totalSupply,[]⟩
    change (if req = req ∧ true = true then some Tokens.Op.supply else none).isSome = true
    simp

theorem shares_total (valid : DSL.CurveLP.Valid ledger) (v : q.method.view = true)
    (target : q.target = token.val) (called : q.method ∈ peer.headers)
    (accepted : q.method.accepts q.args = true) :
    ∃ a, (Timed.Calls.ReadForecast.leaf (σ:=σ) MoveForecast.shares token owner ledger valid).read q v =
      some a :=
  Timed.Calls.ReadForecast.leaf_total valid v target called (by decide +kernel)
    (shareStep valid v called accepted)

theorem supply (valid : DSL.CurveLP.Valid ledger) (v : q.method.view = true)
    (target : q.target = token.val) (header : q.method = Assets.totalSupply)
    (accepted : q.method.accepts q.args = true) :
    ∃ a, (Timed.Calls.ReadForecast.leaf (σ:=σ) MoveForecast.shares token owner ledger valid).read q v =
      some a :=
  shares_total valid v target (by rw [header]; decide +kernel) accepted

end Hence.ThreePool.ReadForecast
