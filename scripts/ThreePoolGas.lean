import Hence.IR.Auto.Progress
import Hence.ThreePool.Ready
import Hence.ThreePool.MoveGas
import Hence.ThreePool.ReadGas
import Hence.ThreePool.GetterGas
import Hence.ThreePool.QueryGas
import Hence.ThreePool.LocalGas
import Hence.ThreePool.LiquidityGas

/-! Only computed results leave Lean. Keep the indices and ordered calls
    paired with the original checked tables. See three_pool_gas.py for
    the read-only CLI and the conditions attached to each entry. -/
namespace ThreePoolGas
open Hence EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed
open DSL.ThreePool ThreePool ThreePool.ReadGas Lean

-- Bind the rule to the same code, initial-state invariant, program and
-- coverage partition used by the exporter. There is no numeric witness
-- in an existential Prop. Only the two policy decisions are executable.
open World.Execution in
theorem localProgress {idx : Nat} {d : DSL.Fixed.Endpoint Pool} {a : Pool}
    {j : World.Execution.State} {f : World.Frame} {r : DSL.Fixed.Result Pool}
    (image : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false) (direct : f.codeAt = f.owner)
    (initial : ThreePool.Ready a (project j f.owner)) (free : ¬Gate.locked j f.owner)
    (row : methods[idx]? = some d) (hit : Coverage.Hit f d) (allow : Coverage.Allows f d)
    (policy : Coverage.eligible ThreePool.groups idx f.readOnly = true)
    (done : FrameProof.Remote.program d a j f = .done r) :
    ∃ t cost need, Coverage.Charge j f t (.returned (FrameProof.payload r.values)) cost need :=
  ThreePool.complete.progress ThreePool.Ready.supplied image native direct initial free row hit
    allow policy done

-- Only the PC 0 prefix through the selector and ABI envelope checks.
-- Do not count either the action's TSTORE or any body cost in this field.
def entryFee (p : Bucket.Plan) (h : DSL.Fixed.Header) :=
  Calls.frameEstimate p { h with view := true } 0

theorem entryFee_eq {p : Bucket.Plan} {h : DSL.Fixed.Header} {f : World.Frame}
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f)) :
    entryFee p h = FixedEntry.fee p f h :=
  Calls.frameEstimate_eq (p := p) (h := { h with view := true }) (budget := 0) hit allow

private def method (h : DSL.Fixed.Header) (idx : Nat) : Json :=
  Json.mkObj [("signature",toJson h.canonical), ("selector",toJson (FixedEntry.tag h)),
    ("entryFee",toJson (entryFee plan h)),
    ("local",toJson (Coverage.eligible ThreePool.groups idx false)),
    ("staticLocal",toJson (Coverage.eligible ThreePool.groups idx true)),
    ("view",toJson h.view), ("minCalldataBytes",toJson h.size)]

private def row (rate : DSL.Fixed.Header → Nat) (b : Calls.ReadEstimate) : Json :=
  Json.mkObj [("signature",toJson b.signature), ("body",toJson b.body),
    ("denialFrame",toJson (b.frame + Calls.Disposition.padding (σ := Pool) (.denied []))),
    ("frame",toJson b.frame), ("reads",toJson (b.methods.map fun h =>
      Json.mkObj [("signature",toJson h.canonical), ("peerGas",toJson (rate h))]))]

private def group {P : List Calls.ReadEstimate → Prop} (indices : List Nat)
    (rate : DSL.Fixed.Header → Nat) (result : Option {bs // P bs}) : Json :=
  Json.mkObj [("indices",toJson indices), ("rows",toJson (result.map fun r => r.val.map (row rate)))]

private def moveGroup {P : List Calls.MoveEstimate → Prop} (indices : List Nat)
    (result : Option {bs // P bs}) : Json :=
  let rows := result.map fun bs => bs.val.map fun b => Json.mkObj
    [("signature",toJson b.signature), ("body",toJson b.body), ("frame",toJson b.frame)]
  Json.mkObj [("indices",toJson indices), ("rows",toJson rows)]

private def getterGroup (indices : List Nat) (table : Option (List Calls.GetterEstimate)) : Json :=
  let rows := table.map fun bs => bs.map fun b => Json.mkObj
    [("signature",toJson b.signature), ("body",toJson b.body), ("frame",toJson b.frame)]
  Json.mkObj [("indices",toJson indices), ("rows",toJson rows)]

#print axioms GetterGas.checked
#print axioms Calls.GetterEstimate.computedRuns
#print axioms QueryGas.ampChecked
#print axioms QueryGas.quotesChecked
#print axioms FrameProof.BoundedReceipt.runs
#print axioms LocalGas.writesChecked
#print axioms LocalGas.applyChecked
#print axioms LocalGas.proposalChecked
#print axioms LocalGas.freezeChecked
#print axioms LocalGas.scheduleChecked
#print axioms localProgress
#print axioms entryFee_eq
#print axioms MoveGas.checked
#print axioms MoveGas.tradeChecked
#print axioms Calls.MoveEstimate.runs
#print axioms LiquidityGas.depositChecked
#print axioms LiquidityGas.removeChecked
#print axioms LiquidityGas.imbalanceChecked
#print axioms LiquidityGas.singleChecked
#print axioms Calls.MoveEstimate.mixedRuns
#print axioms Coins.checked
#print axioms Coins.effects
#print axioms Calls.ReadEstimate.runs
#print axioms Shares.checked
#print axioms Shares.estimateChecked
#print axioms Shares.oneChecked
#print axioms Calls.ReadPeer.runs

#eval IO.println ("READ_GAS " ++ (Json.mkObj [
  ("client",toJson (code.map UInt8.toNat)), ("coin",toJson (Token.code.map UInt8.toNat)),
  ("lp",toJson (CurveLP.code.map UInt8.toNat)),
  ("methods",toJson (methods.zipIdx.map fun (d,i) => method d.header i)),
  ("getters",getterGroup readRows (some GetterGas.checked.val)),
  ("amp",getterGroup quoteA (QueryGas.ampChecked.map (·.val))),
  ("quotes",getterGroup quoteRows (QueryGas.quotesChecked.map (·.val))),
  ("admin",moveGroup admin LocalGas.writesChecked),
  ("apply",moveGroup applying LocalGas.applyChecked),
  ("proposal",moveGroup scheduled LocalGas.proposalChecked),
  ("freeze",moveGroup freezeA LocalGas.freezeChecked),
  ("schedule",moveGroup changeA LocalGas.scheduleChecked),
  ("moves",moveGroup sequenceRows MoveGas.checked),
  ("trade",moveGroup tradeRows MoveGas.tradeChecked),
  ("deposit",moveGroup depositRows LiquidityGas.depositChecked),
  ("remove",moveGroup removeRows LiquidityGas.removeChecked),
  ("imbalance",moveGroup imbalanceRows LiquidityGas.imbalanceChecked),
  ("singleWrite",moveGroup singleWriteRows LiquidityGas.singleChecked),
  ("coins",group remoteRows Calls.queryCost Coins.checked),
  ("shares",group virtualRows Shares.peer.rate Shares.checked),
  ("estimate",group estimateRows Shares.peer.rate Shares.estimateChecked),
  ("single",group singleRows Shares.peer.rate Shares.oneChecked)]).compress)

end ThreePoolGas
