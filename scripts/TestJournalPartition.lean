import FormalEVM.CurveLP.Catalog
import FormalEVM.CurveLP.Replay
import FormalEVM.IR.Auto.Batch.JournalPartition

/-! Actual token execution, no assumed responses. The partition only admits
    direct static ABI failures. Dynamic calls still need their writer proof. -/
namespace FormalEVM.TestJournalPartition
open World World.Execution IR.Auto IR.Auto.Batch ServiceReplay

private def selector (s : String) := EVM.write 4 (EVM.methodID s)
private def writer := EVM.methodID "set_name(string,string)"
private def req (data : Bytes) (keep := true) := JournalReplay.call 101 303 data 500000 1 keep
private def balance := selector "balanceOf(address)"
private def good := balance ++ EVM.write 32 101 ++ [11,12]
private def unknown : Bytes := [0xde,0xad,0xbe,0xef]
private def short := EVM.write 4 writer ++ EVM.write 32 64
private def dirty := EVM.write 32 (2^160)
private def bads := [req [], req (balance.take 3), req unknown false, req (balance ++ dirty),
  req (balance ++ EVM.write 31 101), req (selector "transfer(address,uint256)" ++ dirty ++ EVM.write 32 1),
  req (selector "allowance(address,address)" ++ EVM.write 32 101 ++ dirty)]

private def test : Except String Unit := do
  let .created code post gas := Creation.run CurveLP.init ⟨0,101,303,0,12000000,[]⟩
    | throw "LP creation failed"
  let t : ProjectReplay.Transaction :=
    ⟨some 2,101,303,[],12000000,gas,0,.returned code,post.logs,[],[],[]⟩
  let j := Creation.activate 303 code post {state := {}} {}
  let model := CurveLP.Replay.withQueries (CurveLP.Replay.model 2 []
    "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0)
  let books ← LeafReplay.inspect [model] t j none []
  let d : Option JournalReplay.Deployment := some ⟨j,[],[t],t⟩
  let p := DSL.CurveLP.program
  let classify := fun xs => JournalReplay.partition d xs 303 CurveLP.External.withKeys p writer
  let xs := req good :: bads ++ [req short,req good]
  if classify [req good] != some (0,0) then throw "trailing data changed ABI validity"
  if classify bads != some (0,bads.length) then throw "malformed static requests"
  if classify xs != some (1,bads.length) then throw "writer not distinguished from static rejections"
  if !JournalReplay.checkWriter d xs 303 CurveLP.External.withKeys (CurveLP.Accepts .set_name) then
    throw "writer check failed"
  let starved := JournalReplay.call 101 303 unknown 1 1 true
  if classify [starved] != some (0,1) then throw "missing dispatch exhaustion"
  let some ([low],_) := driveJournal j [starved] | throw "no OOG receipt"
  if !JournalReplay.dispatchMiss low || JournalReplay.dispatchMiss
      {low with receipt := {low.receipt with gasLeft := 1}} ||
      JournalReplay.dispatchMiss {low with frame := (req unknown).frame} then
    throw "unverified dispatch exhaustion"
  let some (samples,_) := JournalReplay.play j xs | throw "execution failed"
  let client : ProjectReplay.Model Nat :=
    {ctor := ⟨[],fun _ _ => pure 111⟩, methods := [], slots := fun _ => []}
  let _ ← JournalReplay.audit client 202 111 books samples
  let some i := books.lookup 303 | throw "missing token book"
  let f := (req unknown).frame
  let omitted := {i with dispatch := []}
  if (LeafReplay.invoke i (req good).frame (.reverted []) []).toOption.isSome ||
      (LeafReplay.invoke omitted (req good).frame (.reverted []) []).toOption.isSome ||
      (LeafReplay.invoke omitted (req short).frame (.reverted []) []).toOption.isSome then
    throw "disabled endpoint or valid call accepted as malformed"
  for tag in ["fallback","receive",""] do
    let sentinel := {DSL.CurveLP.reassign with name := tag}
    let source := LeafReplay.Source.bounded {p with base := {p.base with methods := sentinel :: p.base.methods}}
    if source.staticMiss f || source.staticMiss (req []).frame then throw "fallback ambiguity"
  let observed : List Observation := [⟨.staticCall,f,.returned [],0⟩]
  if (LeafReplay.invoke i f (.reverted []) [⟨303,[],[]⟩]).toOption.isSome ||
      (LeafReplay.invoke i (req short).frame (.reverted []) [] (observed := observed)).toOption.isSome ||
      (LeafReplay.invoke i f (.reverted []) [] (writes := {persistent := [33]})).toOption.isSome ||
      (LeafReplay.invoke i f (.reverted []) [] (writes := {transient := [4]})).toOption.isSome ||
      (LeafReplay.invoke i f (.reverted []) [] (observed := observed)).toOption.isSome then
    throw "accepted dirty rejection"
  let some ([q],_) := driveJournal j [req unknown] | throw "missing empty revert"
  let c := CurveLP.External.withKeys ⟨[],by decide⟩
  let check := JournalReplay.partitionOf c 303 p writer
  for e in [Exit.returned [],.reverted [1],.exception] do
    if (LeafReplay.invoke i f e []).toOption.isSome ||
        (check [{q with receipt := {q.receipt with exit := e}}]).isSome then throw "wrong outcome"
  let nested := {q with frame := {f with owner := 202,codeAt := 202}, receipt := {q.receipt with observed}}
  if (check [nested]).isSome then throw "nested malformed call"
  -- A restricted catalog could fail to admit a valid selector. Its own
  -- filter must never be used to decide that the full ABI cannot succeed.
  let restricted := c.restrict (fun _ _ => false) (by intros; contradiction)
  if (JournalReplay.partitionOf restricted 303 p writer [{q with frame := (req good).frame}]).isSome then
    throw "catalog restriction mistaken for malformed input"

-- A conventional non-bounded profile uses the same width checks.
private def widths (b u : Nat) :=
  let m := {DSL.CurveLP.reassign with name := "configure", inputs := [.bool,.uint8]}
  let data := selector "configure(bool,uint8)" ++ EVM.write 32 b ++ EVM.write 32 u
  (LeafReplay.Source.contract {name := "Control", methods := [m]}).staticMiss (req data).frame

example : !widths 1 255 && widths 2 255 && widths 1 256 := by native_decide
example : test.toOption.isSome = true := by native_decide
end FormalEVM.TestJournalPartition
