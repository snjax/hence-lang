import FormalEVM.IR.Auto.Batch.LeafRead
import FormalEVM.CurveLP.External
import FormalEVM.ThreePool.Virtual
import FormalEVM.ThreePool.Roles

/-! Read the LP supply through the real ThreePool subroutines and checked
STATICCALL. The peer proof covers the contract at the target, independently
of the caller's assumption that the DSL calculation succeeds. -/
namespace TestLeafRead
open FormalEVM EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof
open DSL.ThreePool DSL.ThreePool.Math ThreePool
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

private def peer : Calls.ReadPeer LP.Scope :=
  ⟨CurveLP.External.profile,lpMethods,CurveLP.External.effects (by decide +kernel),rfl⟩

private def traces : List Remote.Hint := [(true,virtualBody)]

private def table (client image : Bytes) :=
  peer.table client plan methods virtualRows traces image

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

private theorem funded : Calls.pricedRows code plan (Eventful.Ready virtualWords storage)
    storage (pick methods virtualRows) traces := by
  unfold traces
  apply Calls.pricedSchedule (indices := virtualRows) entries rfl allTags virtualPaths
  replay_remote_math [virtualBody,storage,virtualWords,ampWords,Triple.Fits,Pool.amp,Pool.supply,
    Assets.read,Assets.totalSupply,amplifier,invariantD,ThreePool.Math.invariantKernel]
    model [getD_mem,norm,mulDiv,rate,unit,precision]

private def budgets : List Calls.ReadEstimate :=
  [⟨"get_virtual_price()", [Assets.totalSupply], 271730, 271948⟩]

private theorem measured : table code CurveLP.code = some budgets := by native_decide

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

#print axioms FormalEVM.IR.Auto.Batch.Timed.Calls.ReadPeer.runs
end TestLeafRead
