import FormalEVM.CurveLP.Code
import FormalEVM.CurveLP.Catalog
import FormalEVM.CurveLP.Replay
import FormalEVM.ThreePool.Code
import FormalEVM.IR.Auto.Batch.QueryNetwork
import FormalEVM.IR.Auto.Batch.JournalDialogue

/-! Exercise the real LP and pool images. Only concrete frame replay opts
into bounded writers. The local selector profile remains unchanged. -/
namespace TestStaticQueries
open FormalEVM World World.Execution IR.Auto.Batch LeafReplay

-- Both computed jumps and skipped PUSH data use the interpreter's instruction scanner.
#guard Query.only CurveLP.code && !World.Execution.Coverage.localOnly CurveLP.code
#guard Query.only [0x61,0xf1,0xf4,0xfa]
#guard !Query.only [0x60,0xfa,0xf1] && !Query.only [0xfa,0xf4] && !Query.only [0xff]

private def localModel := CurveLP.Replay.model 2 []
  "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0
private def lp := CurveLP.Replay.withQueries localModel

#guard (tags localModel).length == 13 && (tags lp).length == 14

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

private def invokeFrame (start : State × Books) (f : Frame) (success := true) :
    Except String (State × Books) := do
  let some (o,node) := LeafReplay.run (Opening.enter {} start.1) f | throw "unsupported frame"
  if o.exit.success != success then throw s!"unexpected outcome for {EVM.read 4 f.data}"
  return (o.pending,← visit 16 start.2 node)

private def rejected {α : Type} (x : Except String α) (reason : String) : Except String Unit := do
  let .error msg := x | throw s!"accepted {reason}"
  if msg != reason then throw msg

/-- Keep the outer ABI and bytes identical. Only change the source interaction. -/
private def replaceQuery (books : Books) (q : DSL.Interaction)
    (body := DSL.CurveLP.rename.method.body.tail) : Except String Books := do
  let some i := books.lookup 303 | throw "missing LP"
  let a := DSL.CurveLP.rename
  let m := {a.method with body := ⟨[],.call q⟩ :: body}
  let p := {DSL.CurveLP.program with writers := [{a with method := m}]}
  if !p.runtime.valid || p.abi != DSL.CurveLP.program.abi then throw "invalid DSL variant"
  let model := {lp with program := .bounded p}
  return [(303,{i with model, dispatch := routes model.program true})]

/-- The same executed child must also satisfy the queried contract's own DSL.
A caller that accepts several owner values cannot conceal a changed view. -/
private def checkOwner (node : FrameReplay.Node) (d : DSL.Fixed.Endpoint Nat) :
    Except String Unit := do
  let .frame _ f out [(.staticCall,.frame _ g r [] _)] _ := node | throw "expected owner frame"
  let model : ProjectReplay.Model Nat :=
    {ctor := ⟨[],fun _ _ => pure 111⟩, methods := [d], slots := fun n => [n]}
  let t : ProjectReplay.Transaction :=
    ⟨none,f.sender,f.owner,f.data,f.gas,0,0,out.exit,[],[⟨.staticCall,g.sender,g.owner,g.data,r.exit⟩],[],[]⟩
  ProjectReplay.checkViews [(EVM.methodID d.header.canonical,d)] model 202 111 t

private def requests (start : State × Books) (correct : DSL.Fixed.Endpoint Nat) :
    Except String Unit := do
  let network : List Proof.Bundle.Item := [⟨303,[],CurveLP.code,0,0,{},[]⟩]
  let input (f : Frame) (keep := true) : IR.Auto.ServiceReplay.Request :=
    {frame := f,opening := some {},keep}
  let xs := [input (rename [1] [2]) false, input (call 111 "name()" []),
    input (rename [3] [4]), input (call 111 "symbol()" [])]
  let classified (is : List IR.Auto.ServiceReplay.Request) := JournalReplay.classifiedAt
    start.1 is 303 CurveLP.External.withKeys (EVM.methodID "set_name(string,string)")
  let approve := call 111 "approve(address,uint256)" (EVM.write 32 222 ++ EVM.write 32 300)
  let read := call 111 "allowance(address,address)" (EVM.write 32 111 ++ EVM.write 32 222)
  let localCalls := [input approve false, input read, input approve, input read]
  if !(classified localCalls 0) || classified localCalls 1 then throw "local approval misclassified"
  if !(classified xs 2) || classified xs 1 || classified xs 0 then throw "hidden LP callback"
  if classified [input (call 111 "unknown()" [])] 0 then throw "unsupported local frame"
  let ready := JournalReplay.ready network (JournalReplay.ledgerKeys [303] []) start.1
  if !ready xs then throw "request domain unexpectedly rejected"
  if ready [input {rename [] [] with codeAt := 202}] ||
      ready [input {rename [] [] with owner := 202, codeAt := 202}] ||
      JournalReplay.ready network (fun _ => false) start.1 xs then throw "bad domain admitted"
  let some (qs,_) := JournalReplay.play start.1 xs | throw "unsupported journal"
  let check (endpoint : DSL.Fixed.Endpoint Nat) (books : Books) :=
    JournalReplay.audit {ctor := ⟨[],fun _ _ => pure 111⟩,methods := [endpoint],slots := fun _ => []}
      202 111 books qs
  let _ ← check correct start.2
  let selector := EVM.methodID "set_name(string,string)"
  let view := EVM.methodID "owner()"
  let model : ProjectReplay.Model Nat :=
    {ctor := ⟨[],fun _ _ => pure 111⟩,methods := [correct],slots := fun _ => []}
  let record := JournalReplay.observe model 202 303 selector view
  let (_,rows) ← JournalReplay.auditWith model 202 111 start.2 qs record []
  if rows.length != 2 || rows.reverse.map (·.parent) != JournalReplay.selected 303 selector qs ||
      !rows.all (JournalReplay.Visit.valid model 202) then throw "missing discarded dialogue"
  let q :: _ := qs | throw "missing discarded sample"
  let bad := call 111 "set_name(string,string)" (EVM.write 32 64)
  let some ([failed],_) := JournalReplay.play start.1 [input bad] | throw "missing bad input"
  let (_, [.malformed a attempt]) ← JournalReplay.auditWith model 202 111 start.2 [failed] record []
    | throw "bad input wasn't rejected"
  if !JournalReplay.rejects a attempt then throw "bad rejection"
  -- The same writer can exhaust gas before a well-formed query or before
  -- rejecting a short ABI head. The following funded retry must still run.
  let low := [input {q.frame with gas := 1},input {bad with gas := 1} false,input q.frame]
  let some (samples,_) := JournalReplay.play start.1 low | throw "missing low-budget samples"
  let (_,visits) ← JournalReplay.auditWith model 202 111 start.2 samples record []
  let [.query _,.exhausted _ short,.exhausted _ full] := visits
    | throw "exhaustion not distinguished from ABI rejection"
  if !visits.all (JournalReplay.Visit.valid model 202) ||
      visits.reverse.map (·.parent) != JournalReplay.selected 303 selector samples ||
      JournalReplay.rejects a short || JournalReplay.exhausted a failed then
    throw "incorrect pre-query classification"
  for forged in [{full with frame := q.frame},
                 {full with receipt.result.gasLeft := 1},
                 {full with receipt.result.exit := .reverted []},
                 {full with receipt.children := q.receipt.children},
                 {full with receipt.result.observed := q.receipt.result.observed},
                 {full with receipt.writes.persistent := [0]},
                 {full with receipt.writes.transient := [1]},
                 {full with receipt.result.pending.ledger.state.logs := [⟨303,[],[]⟩]},
                 {full with receipt.result.pending.ledger.state.refund := 1},
                 {full with entry.ledger.code := fun _ => [0x50]}] do
    if JournalReplay.exhausted a forged then throw "forged gas exhaustion"
  rejected (record [] 111 start.2 {full with frame := q.frame}) "unverified writer exception"
  rejected (record [] 111 start.2 {q with receipt.result.exit := .exception}) "unverified writer exception"
  for forged in [{failed with receipt.result.exit := .returned []},
                 {failed with receipt.result.exit := .exception},
                 {failed with receipt.result.exit := .reverted [1]},
                 {failed with receipt.children := q.receipt.children},
                 {failed with receipt.result.observed := q.receipt.result.observed},
                 {failed with receipt.writes.persistent := [0]},
                 {failed with receipt.writes.transient := [1]}] do
    rejected (record [] 111 start.2 forged) "invalid pre-query rejection"
  rejected (record [] 111 start.2 {failed with frame := q.frame}) "expected one static view"
  rejected (StaticQueries.decode {a with params := [.text 65]} []) "unsupported writer capacity"
  -- Equal calldata, selector and encoded return word. Neither comparing bytes
  -- alone nor invoking the two DSLs independently detects this ABI change.
  let wrongType ← replaceQuery start.2
    ⟨.scalar "issuer",{DSL.CurveLP.owner with output := .uint},[],.abi,.closed⟩
    (⟨[],.require (.eq (.response 0) (.lit 111)) none⟩ :: DSL.CurveLP.labels)
  let _ ← check correct wrongType
  rejected (record [] 111 wrongType q) "query ABI differs"
  let wrongView := {correct with header.outputs := [.scalar .uint]}
  let _ ← check wrongView start.2
  rejected (JournalReplay.observe {model with methods := [wrongView]} 202 303 selector view []
    111 start.2 q) "query ABI differs"
  rejected (record [] 111 start.2 {q with receipt.result.observed := []}) "view observation differs"
  rejected (JournalReplay.observe model 202 303 selector (EVM.methodID "admin()") []
    111 start.2 q) "unexpected static view"
  rejected (check (DSL.Fixed.query "owner" [] .address fun s _ => DSL.Fixed.Flow.done (s+1))
    start.2) "DSL output differs"
  let wrong ← replaceQuery start.2 ⟨.addr 101,DSL.CurveLP.owner,[],.abi,.closed⟩
  rejected (check correct wrong) "query frame differs"

-- Self entry is legal only for a read that fails at the actual dispatch.
-- Mutations below keep the outer receipt unchanged.
private def failedSelf : Except String Unit := do
  let start ← boot
  let state ← invokeFrame start (call 101 "set_minter(address)" (EVM.write 32 303))
  let some (_,node) := LeafReplay.run (Opening.enter {} state.1) (rename [65] [66])
    | throw "missing self lookup"
  let .frame initial f o [(.staticCall,child)] w := node | throw "missing child"
  let .frame j g r [] z := child | throw "not isolated"
  if o.exit != .reverted [] || r.exit != .reverted [] || g.owner != 303 || !g.readOnly then
    throw "incorrect self lookup"
  let _ ← visit 16 state.2 node
  let refuse := fun k a b cs writes =>
    rejected (visit 16 state.2 (.frame initial f o [(k,.frame j a b cs writes)] w))
      "query into tracked provider"
  refuse (.call 0) g r [] z
  refuse .staticCall {g with readOnly := false} r [] z
  refuse .staticCall {g with data := (call 303 "name()" []).data} r [] z
  refuse .staticCall g {r with exit := .returned (EVM.write 32 111)} [] z
  refuse .staticCall g {r with exit := .exception, gasLeft := 0} [] z
  refuse .staticCall g r [(.staticCall,child)] z
  refuse .staticCall g r [] {z with transient := [0]}
  refuse .staticCall g r [] {z with persistent := [0]}

example : failedSelf.toOption.isSome = true := by native_decide

private def exercise : Except String Unit := do
  let start ← boot
  let x := List.replicate 64 (0x80 : UInt8)
  let y := [0,0xff,0]
  let before ← invokeFrame start (rename x y) false
  let state ← invokeFrame before (call 101 "set_minter(address)" (EVM.write 32 202))
  let some (_,node) := LeafReplay.run (Opening.enter {} state.1) (rename x y) | throw "missing rename"
  let .frame initial frame o [(.staticCall, child)] writes := node | throw "missing STATICCALL"
  let .frame j g r [] z := child | throw "missing owner"
  if g.codeAt != 202 || g.sender != 303 || r.exit != .returned (EVM.write 32 111) then
    throw "owner result differs"
  let owner : DSL.Fixed.Endpoint Nat :=
    DSL.Fixed.query "owner" [] .address fun s _ => DSL.Fixed.Flow.done s
  checkOwner node owner
  requests state owner
  rejected (checkOwner node (DSL.Fixed.query "owner" [] .address fun s _ => DSL.Fixed.Flow.done (s+1)))
    "DSL output differs"
  rejected (checkOwner node {owner with header.view := false}) "invalid nested view"
  rejected (checkOwner node {owner with
    body := fun s _ _ => pure {state := s+1, values := [s]}}) "nested view changes client state"
  let q : DSL.Interaction := ⟨.scalar "issuer",DSL.CurveLP.owner,[],.abi,.closed⟩
  let wrongTarget ← replaceQuery state.2 {q with target := .addr 101}
  rejected (visit 16 wrongTarget node) "query frame differs"
  let wrongSig ← replaceQuery state.2 {q with method := {q.method with name := "admin"}}
  rejected (visit 16 wrongSig node) "query frame differs"
  let wrongDependency ← replaceQuery state.2 {q with dependency := .certified "owner"}
  rejected (visit 16 wrongDependency node) "unsupported query policy"
  let changedChild := fun k tree => visit 16 state.2 (.frame initial frame o [(k,tree)] writes)
  rejected (changedChild (.call 0) child) "expected isolated STATICCALL"
  rejected (changedChild .staticCall (.frame j g r [(.staticCall,child)] z)) "expected isolated STATICCALL"
  rejected (changedChild .staticCall (.frame j g {r with exit := .returned [1]} [] z)) "leaf failure differs"
  let _ ← invokeFrame state {frame with data := frame.data ++ [0xff]}
  let overlap := EVM.write 32 65 ++ EVM.write 32 65 ++ [0xff] ++ EVM.write 32 3 ++ y
  let shared ← invokeFrame state (call 111 "set_name(string,string)" overlap)
  let shared ← invokeFrame shared (call 111 "name()" [])
  let _ ← invokeFrame shared (call 111 "symbol()" [])
  -- Unaligned, reversed, overlapping, dirty and aliased with the head itself.
  let decoder := StaticQueries.arguments DSL.CurveLP.rename
  let same (data a b : Bytes) : Except String Unit := do
    let decoded ← decoder data
    if some decoded != DSL.CurveLP.rename.args [.text a,.text b] then throw "wrong string values"
  same overlap y y
  same (EVM.write 32 98 ++ EVM.write 32 64 ++ EVM.write 32 1 ++ [3,255] ++
    EVM.write 32 2 ++ [1,2,7]) [1,2] [3]
  same (List.replicate 64 0) [] []
  let mixed := {DSL.CurveLP.rename with params := [.scalar, .text 1, .text 0]}
  let decoded ← StaticQueries.arguments mixed (EVM.write 32 42 ++ EVM.write 32 128 ++
    EVM.write 32 96 ++ EVM.write 32 0 ++ EVM.write 32 1 ++ [7,9])
  if some decoded != mixed.args [.scalar 42,.text [7],.text []] then throw "mixed arguments differ"
  rejected (decoder (overlap.take 63)) "short writer calldata"
  rejected (decoder (overlap.dropLast)) "truncated writer string"
  rejected (decoder (EVM.write 32 (2^256-32) ++ overlap)) "invalid writer offset"
  rejected (decoder (EVM.write 32 0 ++ EVM.write 32 33)) "invalid writer offset"
  rejected (decoder (EVM.write 32 0 ++ EVM.write 32 64 ++ EVM.write 32 33 ++ x))
    "oversized writer string"
  rejected (StaticQueries.arguments DSL.CurveLP.rename (EVM.write 32 64 ++ EVM.write 32 96 ++
    EVM.write 32 (2^256-1))) "oversized writer string"
  let denied ← invokeFrame state {rename x y with sender := 112} false
  let denied ← invokeFrame denied {rename x y with readOnly := true} false
  let changed ← invokeFrame denied (rename x y)
  let changed ← invokeFrame changed (call 112 "name()" [])
  let changed ← invokeFrame changed (call 112 "symbol()" [])
  let short ← invokeFrame changed (rename [0xff] [])
  let short ← invokeFrame short (call 112 "name()" [])
  let short ← invokeFrame short (call 112 "symbol()" [])
  if short.1.ledger.state.current 303 CurveLP.extraKey == 0 then throw "expected stale physical tail"
  let again ← invokeFrame short (rename (List.replicate 33 65) (List.replicate 32 0))
  let _ ← invokeFrame again (call 112 "name()" [])
  pure ()

example : exercise.toOption.isSome = true := by native_decide

end TestStaticQueries
