import FormalEVM.CurveLP.Code
import FormalEVM.CurveLP.Catalog
import FormalEVM.CurveLP.Replay
import FormalEVM.ThreePool.Code
import FormalEVM.IR.Auto.Batch.JournalDialogue

/-! Exhaust the gas inside the real pool view invoked by the LP. -/
namespace TestStaticChildGas
open FormalEVM World World.Execution IR.Auto.Batch LeafReplay

private def initialName := "Curve.fi DAI/USDC/USDT".toUTF8.toList
private def initialSymbol := "3Crv".toUTF8.toList
private def localModel := CurveLP.Replay.model 2 [] initialName initialSymbol 18 0
private def lp := CurveLP.Replay.withQueries localModel

private def boot : Except String (State × Books) := do
  let .created code post gas := Creation.run CurveLP.init ⟨0,101,303,0,12000000,[]⟩
    | throw "LP creation failed"
  if code != CurveLP.code then throw "LP runtime differs"
  let t : ProjectReplay.Transaction :=
    ⟨some 2,101,303,[],12000000,gas,0,.returned code,post.logs,[],[],[]⟩
  let j := Creation.activate 303 code post {state := {}} {}
  let books ← inspect [lp] t j none []
  let args := [111,401,402,403,303,100,4000000,0].flatMap (EVM.write 32)
  let .created pool s _ := Creation.run (ThreePool.init ++ args) ⟨0,101,202,0,12000000,[]⟩
    | throw "pool creation failed"
  if pool != ThreePool.code then throw "pool runtime differs"
  return (Creation.activate 202 pool s j.ledger {},books)

private def call (sender : Address) (sig : String) (args : Bytes) : Frame :=
  ⟨303,303,sender,0,EVM.write 4 (EVM.methodID sig) ++ args,400000,false⟩

private def payload (bs : Bytes) :=
  EVM.write 32 bs.length ++ bs ++ List.replicate (32 * EVM.words bs.length - bs.length) 0
private def rename (x y : Bytes) :=
  call 111 "set_name(string,string)"
    (EVM.write 32 64 ++ EVM.write 32 (64 + (payload x).length) ++ payload x ++ payload y)

private def start : Except String (State × Books) := do
  let (j,books) ← boot
  let init := call 101 "set_minter(address)" (EVM.write 32 202)
  let some (o,node) := LeafReplay.run (Opening.enter {} j) init | throw "unsupported set_minter"
  if !o.exit.success then throw "set_minter failed"
  return (o.pending,← visit 16 books node)

private def input (f : Frame) : IR.Auto.ServiceReplay.Request :=
  {frame := f,opening := some {},keep := true}

private def x : Bytes := List.replicate 40 65
private def y : Bytes := [66,67]

private def model : ProjectReplay.Model Nat :=
  {ctor := ⟨[],fun _ _ => pure 111⟩,slots := fun _ => [],
   methods := [DSL.Fixed.query "owner" [] .address fun s _ => DSL.Fixed.Flow.done s]}

private def audit (books : Books) (qs : List JournalReplay.Sample) :
    Except String (List (JournalReplay.Visit Nat)) := do
  let selector := EVM.methodID "set_name(string,string)"
  let record := JournalReplay.observe model 202 303 selector (EVM.methodID "owner()")
  let (_,rows) ← JournalReplay.auditWith model 202 111 books qs record []
  if rows.reverse.map (·.parent) != JournalReplay.selected 303 selector qs ||
      !rows.all (JournalReplay.Visit.valid model 202) then throw "invalid writer coverage"
  return rows

private def exercise : Except String Unit := do
  let (j,books) ← start
  -- The last unit of gas distinguishes two child exits with identical
  -- gasLeft. In both cases the caller still runs out of gas.
  let attempt (gas : Nat) := input {rename x y with gas}
  let read := input (call 112 "name()" [])
  let xs := [attempt 6000,attempt 7380,attempt 7381,read,attempt 45000,read]
  let some (qs,_) := JournalReplay.play j xs | throw "unsupported frame"
  let [low,short,exactGas,before,ok,after] := qs | throw "missing frame"
  for q in [low,short,exactGas] do
    let o := q.receipt.result
    if (o.exit != .exception && o.exit != .reverted []) || !q.receipt.writes.persistent.isEmpty then
      throw "unexpected parent outcome"
  if before.receipt.result.exit != .returned (EVM.write 32 32 ++ payload initialName) ||
      ok.receipt.result.exit != .returned [] ||
      after.receipt.result.exit != .returned (EVM.write 32 32 ++ payload x) then
    throw "unexpected name before or after retry"
  for q in [low,short] do
    let [(.staticCall,.frame entry f out [] w)] := q.receipt.children | throw "missing owner()"
    if out.exit != .exception || out.gasLeft != 0 || !LeafBudget.check entry f w then
      throw "owner() did not run out of gas"
  let [(.staticCall,.frame entry f out [] w)] := short.receipt.children | throw "missing short call"
  let [(.staticCall,.frame _ g res [] _)] := exactGas.receipt.children | throw "missing exact call"
  let response := Exit.returned (EVM.write 32 111)
  if f.gas + 1 != g.gas || res.gasLeft != 0 || res.exit != response then
    throw "owner() gas boundary shifted"

  let rows ← audit books qs
  let [.query a,.query b,.query c,.query d] := rows.reverse | throw "lost a static query"
  for r in [a,b] do
    if r.child.exit != .exception || r.child.gasLeft != 0 || r.plan.result != .failure .empty then
      throw "failed owner query authorized a rename"
  for r in [c,d] do
    if r.child.exit != response || r.plan.result != .success 0 then throw "lost owner response"
  -- Change the tree and observation together. Crossing the gas boundary
  -- cannot be detected by inspecting the outer exit or the remaining gas.
  let forged (frame : Frame) (exit : Exit) (gasLeft : Nat) :=
    {short with receipt.children := [(.staticCall,.frame entry frame {out with exit,gasLeft} [] w)],
                receipt.result.observed := [⟨.staticCall,frame,exit,gasLeft⟩]}
  for q in [short,exactGas] do
    discard <| audit books [q]
  for (label,q) in [
      ("successful reply",forged f response 0),
      ("revert",forged f (.reverted []) 0),
      ("unspent gas",forged f .exception 1),
      ("forwarded gas",forged g .exception 0),
      ("funded child",{short with frame := exactGas.frame}),
      ("short child",{exactGas with frame := short.frame}),
      ("parent writes",{short with receipt.writes.persistent := [1]}),
      ("missing child",{short with receipt.children := [],receipt.result.observed := []})] do
    if (audit books [q]).toOption.isSome then throw s!"accepted forged {label}"
  for r in [b,c,d] do
    if (JournalReplay.Visit.query {r with child.gasLeft := r.child.gasLeft + 1}).valid model 202 ||
        (JournalReplay.Visit.query {r with child.frame.gas := r.child.frame.gas + 1}).valid model 202 then
      throw "validity accepted a detached gas observation"
  if (JournalReplay.Visit.query {b with plan := c.plan}).valid model 202 then
    throw "validity accepted a successful plan for a failed query"

example : exercise.toOption.isSome = true := by native_decide
end TestStaticChildGas
