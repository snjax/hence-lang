import FormalEVM.ThreePool.MoveGas
import FormalEVM.ThreePool.ReadGas

/-! Only computed results leave Lean. Keep the indices and ordered calls
    paired with the original checked tables. See three_pool_gas.py for
    the read-only CLI and the conditions attached to each entry. -/
namespace ThreePoolGas
open FormalEVM EVM IR IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed
open DSL.ThreePool ThreePool ThreePool.ReadGas Lean

private def method (h : DSL.Fixed.Header) : Json :=
  Json.mkObj [("signature",toJson h.canonical), ("selector",toJson (FixedEntry.tag h)),
    ("view",toJson h.view), ("minCalldataBytes",toJson h.size)]

private def row (rate : DSL.Fixed.Header → Nat) (b : Calls.ReadEstimate) : Json :=
  Json.mkObj [("signature",toJson b.signature), ("body",toJson b.body),
    ("frame",toJson b.frame), ("reads",toJson (b.methods.map fun h =>
      Json.mkObj [("signature",toJson h.canonical), ("peerGas",toJson (rate h))]))]

private def group {P : List Calls.ReadEstimate → Prop} (indices : List Nat)
    (rate : DSL.Fixed.Header → Nat) (result : Option {bs // P bs}) : Json :=
  Json.mkObj [("indices",toJson indices), ("rows",toJson (result.map fun r => r.val.map (row rate)))]

private def moveGroup : Json :=
  let rows := MoveGas.checked.map fun bs => bs.val.map fun b => Json.mkObj
    [("signature",toJson b.signature), ("body",toJson b.body), ("frame",toJson b.frame)]
  Json.mkObj [("indices",toJson sequenceRows), ("rows",toJson rows)]

#print axioms MoveGas.checked
#print axioms Calls.MoveEstimate.runs
#print axioms Coins.checked
#print axioms Coins.effects
#print axioms Calls.ReadEstimate.runs
#print axioms Shares.checked
#print axioms Calls.ReadPeer.runs

#eval IO.println ("READ_GAS " ++ (Json.mkObj [
  ("client",toJson (code.map UInt8.toNat)), ("coin",toJson (Token.code.map UInt8.toNat)),
  ("lp",toJson (CurveLP.code.map UInt8.toNat)), ("methods",toJson (methods.map (method ·.header))),
  ("moves",moveGroup), ("coins",group remoteRows Calls.queryCost Coins.checked),
  ("shares",group virtualRows Shares.peer.rate Shares.checked)]).compress)

end ThreePoolGas
