import FormalEVM.CurveLP.Code
import FormalEVM.CurveLP.Catalog
import FormalEVM.CurveLP.Replay
import FormalEVM.ThreePool.Code
import FormalEVM.IR.Auto.Batch.JournalDialogue

/-! Replay the LP querying the real pool before exhausting the gas in its own frame. -/
namespace TestStaticExhaustion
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
  let xs := [10000,25000,45000].flatMap fun gas =>
    [input {rename x y with gas}, input (call 112 "name()" []), input (call 112 "symbol()" [])]
  let some (qs,_) := JournalReplay.play j xs | throw "unsupported frame"
  let [early,a,b,late,c,d,ok,e,f] := qs | throw "missing frame"
  for q in [early,late] do
    if q.receipt.result.exit != .exception || q.receipt.result.gasLeft != 0 then
      throw "expected exhausted parent"
  if !early.receipt.writes.persistent.isEmpty || late.receipt.writes.persistent.length != 3 ||
      ok.receipt.writes.persistent.length != 4 || ok.receipt.result.exit != .returned [] ||
      ok.receipt.result.gasLeft == 0 then throw "unexpected write boundary"
  -- All requests commit. Only EVM rollback protects these two pairs of reads.
  for (q,bs) in [(a,initialName),(b,initialSymbol),(c,initialName),(d,initialSymbol),(e,x),(f,y)] do
    if q.receipt.result.exit != .returned (EVM.write 32 32 ++ payload bs) then
      throw "incorrect label after rename"
  let rows ← audit books qs
  if rows.length != 3 then throw "expected three owner queries"
  for row in rows do
    let .query r := row | throw "missing owner dialogue"
    if r.child.exit != .returned (EVM.write 32 111) || r.plan.result != .success 0 then
      throw "owner did not authorize rename"

  -- Each unmodified sample must pass in isolation before testing mutations.
  for q in [early,late,ok] do
    discard <| audit books [q]
  let [(.staticCall,.frame opening child out [] w)] := late.receipt.children
    | throw "missing pool query"
  -- Forge both copies, so internal consistency alone cannot validate the child.
  let altered (exit : Exit) (gas : Nat) :=
    {late with receipt.children := [(.staticCall,.frame opening child {out with exit,gasLeft := gas} [] w)],
               receipt.result.observed := [⟨.staticCall,child,exit,gas⟩]}
  -- Also forge rollback and zero gas on a funded call that actually completed.
  let funded := {ok with receipt.result.exit := .exception, receipt.result.gasLeft := 0,
                         receipt.result.pending := ok.entry}
  let cases := [
    ("owner",altered (.returned (EVM.write 32 112)) out.gasLeft),
    ("child gas",altered out.exit (out.gasLeft + 1)),
    ("parent gas",{early with receipt.result.gasLeft := 1}),
    ("funded exception",funded),
    ("extra write",{early with receipt.writes.persistent := [0]}),
    ("missing writes",{late with receipt.writes.persistent := []}),
    ("wrong keys",{late with receipt.writes.persistent := [1,2,3]}),
    ("transient write",{late with receipt.writes.transient := [1]}),
    ("escaped writes",{late with receipt.result.pending := ok.receipt.result.pending})]
  for (label,q) in cases do
    if (audit books [q]).toOption.isSome then throw s!"accepted forged {label}"

example : exercise.toOption.isSome = true := by native_decide
end TestStaticExhaustion
