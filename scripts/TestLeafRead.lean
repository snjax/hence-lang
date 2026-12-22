import Hence.ThreePool.ReadGas

/-! Read the LP supply through the real ThreePool subroutines and checked
STATICCALL. The peer proof covers the contract at the target, independently
of the caller's assumption that the DSL calculation succeeds. -/
namespace TestLeafRead
open Hence EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof
open DSL.ThreePool ThreePool
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

open ThreePool.ReadGas.Shares

#eval (table code CurveLP.code).map fun rows =>
  rows.map fun b => (b.signature,b.methods.map (·.canonical),b.body,b.frame)

-- A real prediction needs only facts from the LP profile and the DSL.
example {j : World.Execution.State} {f : World.Frame} {σ : Type}
    {scope : LP.Scope} {s : DSL.State} {out : DSL.Fixed.Result σ}
    {target : World.Address} {k : DSL.Fixed.Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    (native : World.Calls.precompile target = false) (other : target ≠ f.owner)
    (loaded : j.ledger.code target = CurveLP.code) (valid : DSL.CurveLP.Valid s)
    (rep : CurveLP.Represents scope (World.Execution.project j target) s)
    (next : peer.Predict j f out (k (.returned [DSL.LP.supply s])) []) :
    peer.Predict j f out (.call ⟨target.val,Assets.totalSupply,[]⟩ k) [Assets.totalSupply] :=
  .query (scope := scope) (s := s) (target := target) (n := DSL.LP.supply s)
    rfl (by change Assets.totalSupply ∈ lpMethods; decide +kernel) native other loaded (fun _ eq => ⟨valid,rep.same eq⟩)
    (fun _ h => congrArg DSL.Outcome.result
      ((DSL.CurveLP.view_iff (v := .totalSupply) (static := true) valid f.owner.isLt
        (by simp [DSL.CurveLP.View.Valid,DSL.CurveLP.View.args])).mp h).1) next

-- No prediction may replace an enabled read with a refusal.
example {s : DSL.State} {owner target : World.Address} (valid : DSL.CurveLP.Valid s) :
    ¬ peer.Rejects owner s ⟨target.val,Assets.totalSupply,[]⟩ := by
  intro h
  exact h (⟨.success (DSL.LP.supply s),[]⟩,s)
    ((DSL.CurveLP.view_iff (v := .totalSupply) (static := true) valid owner.isLt
        (by simp [DSL.CurveLP.View.Valid,DSL.CurveLP.View.args])).mpr ⟨rfl,rfl⟩) _ rfl

example : 2047 - World.Calls.forwarded 2047 2047 = 31 ∧
    2048 - World.Calls.forwarded 2048 2048 = 32 := by decide +kernel

private def budgets : List Calls.ReadEstimate :=
  [⟨"get_virtual_price()", [Assets.totalSupply], 271730, 271948⟩]

private theorem measured : table code CurveLP.code = some budgets := by native_decide

example : estimateChecked.map (·.val) =
    some [⟨"calc_token_amount(uint256[3],bool)", [Assets.totalSupply], 447550, 447779⟩] :=
  by native_decide

example : oneChecked.map (·.val) =
    some [⟨"calc_withdraw_one_coin(uint256,int128)", [Assets.totalSupply], 445248, 445477⟩] :=
  by native_decide

example : obligations (fun d b => ∃ t : Remote.Hint,
    Calls.PricedFrame code plan (Eventful.Ready virtualWords storage) storage d t.2 ∧
    Calls.priceReadWith (Calls.priceSchedule peer.rate) plan lpMethods d.header t = some b)
    (pick methods virtualRows) budgets :=
  peer.table_funded funded measured

-- Alter the PUSH4 selector in the client. The entry table remains intact.
private def tamper : Bytes → Bytes
  | 0x63::0x18::0x16::0x0d::0xdd::xs => 0x63::0x18::0x16::0x0d::0xde::xs
  | x::xs => x::tamper xs
  | [] => []

example : GatedBucket.check (tamper code) plan true = true ∧
    table (tamper code) CurveLP.code = none ∧
    table code (CurveLP.code.set 0 0xfe) = none ∧
    table code Token.code = none := by native_decide

example : peer.table code plan methods virtualRows traces CurveLP.code coinMethods = none ∧
    peer.table code plan methods virtualRows traces CurveLP.code [Assets.issue] = none ∧
    peer.table code plan methods virtualRows traces CurveLP.code
      [Assets.totalSupply,Assets.totalSupply] = none := by native_decide

-- A selector tracked before an opaque local routine must not reach a read.
example : Calls.readHeaders peer.headers
    (.kernel amplifier 0 (.invoke 42 99 .reply)) (some (FixedEntry.tag Assets.totalSupply)) = none := by
  native_decide

#print axioms Hence.IR.Auto.Batch.Timed.Calls.ReadPeer.runs
end TestLeafRead
