import FormalEVM.IR.Auto.Batch.ServiceTrace
import FormalEVM.Market.Code
import FormalEVM.Exchange.State
import FormalEVM.DSL.Exchange.Program

namespace FormalEVM.TestServiceBudget
open World World.Execution IR.Auto.Batch

private def frame (sig : String) (gas : Nat) (readOnly := false) : Frame :=
  ⟨22,22,21,0,EVM.write 4 (EVM.methodID sig),gas,readOnly⟩

private def entry (code : Bytes) (leaf : Bytes := []) : State :=
  {ledger := {state := {}, code := fun a => if a == 22 then code else leaf}}

private def replay (p : DSL.Service.Program) (l : ServiceTrace.Layout) (j : State)
    (f : Frame) (r : FrameReplay.Run) : Except String ServiceTrace.Books :=
  ServiceTrace.visit p l EVM.methodID 2 [] [(22,[])]
    (.frame j f r.result r.children r.writes)

private def market : Except String Unit := do
  let j := entry Market.code
  let l : ServiceTrace.Layout := {
    slot := fun | .scalar "factory" => some Exchange.factorySlot
                | .scalar "token" => some 0
                | _ => none
    observed := [.scalar "factory",.scalar "token"] }
  let f := frame "factoryAddress()" 1
  let some r := FrameReplay.run j f | throw "missing market frame"
  if r.result.exit != .exception then throw "expected gas shortage"
  let visit := replay DSL.Exchange.Full.program l j
  let book ← visit f r
  if book != [(22,[])] then throw "changed book"
  let retry := {f with gas := 100000}
  let some ok := FrameReplay.run j retry | throw "missing market retry"
  if ok.result.exit != .returned (EVM.write 32 0) then throw "factory getter differs"
  discard <| visit retry ok
  if (visit retry r).toOption.isSome then throw "unfunded receipt reused with a funded frame"
  if (visit f {r with result := {r.result with gasLeft := 1}}).toOption.isSome then
    throw "accepted excess gas"
  if (visit f {r with writes := {transient := [1]}}).toOption.isSome then
    throw "accepted fabricated write"
  let changed := {j with ledger := {j.ledger with state := {current := fun _ _ => 1}}}
  if (visit f {r with result := {r.result with pending := changed}}).toOption.isSome then
    throw "accepted a changed service book"
  -- A real static write fault still follows the DSL's staticViolation path.
  let setup := frame "setup(address)" 100000 true
  let setup := {setup with data := setup.data ++ EVM.write 32 23}
  let some denied := FrameReplay.run j setup | throw "missing static setup"
  if denied.result.exit != .exception ||
      QueryBudget.rolledBack true j setup denied.result denied.children denied.writes then
    throw "static violation misclassified as budget exhaustion"
  discard <| visit setup denied

private def action (name : String) : DSL.Service.Action :=
  .rule {clause := .call ⟨.addr 23,⟨name,[],.bool,.nonpayable⟩,[],.abi,.closed⟩}

private def model (second := "check") : DSL.Service.Program := {
  base := {contract := {name := "Probe", methods := [], scalars := ["ready"]}}
  methods := [⟨"fire",[],[],false,.branch [action "bump"] (.response 0)
    (.finish [action second, .rule {clause := .write (.scalar "ready") (.assign (.lit 1))},
              action "ack"] []) (.finish [] [])⟩] }

private def layout : ServiceTrace.Layout :=
  {slot := fun _ => some 0, observed := [.scalar "ready"]}

private def invoke (method : String) : Bytes :=
  [0x63] ++ EVM.write 4 (EVM.methodID (method ++ "()")) ++
    [0x5f,0x52,0x5f,0x5f,0x60,4,0x60,28,0x5f,0x60,23,0x5a,0xf1,0x50]

-- Two real, successful children and an unaffordable parent SSTORE.
-- With a larger budget the parent commits and reaches a third child.
private def series : Except String Unit := do
  let store : Bytes := [0x60,1,0x5f,0x55]
  let parent := invoke "bump" ++ invoke "check" ++ store ++ invoke "ack" ++ [0]
  let leaf := store ++ [0x60,1,0x5f,0x52,0x60,32,0x5f,0xf3]
  let j := entry parent leaf
  let f := frame "fire()" 30000
  let some r := FrameReplay.run j f | throw "missing OOG"
  let [(.call 0,.frame start child answer [] w),other] := r.children | throw "missing child prefix"
  if answer.exit != .returned (EVM.write 32 1) || answer.pending.ledger.state.current 23 0 != 1 ||
      r.result.exit != .exception || r.result.pending.ledger.state.current 23 0 != 0 then
    throw "missing child write or parent rollback"
  let visit := replay (model "check") layout j
  if (← visit f r) != [(22,[])] then throw "book not rolled back"
  let .error "child calldata differs" := replay (model "other") layout j f r
    | throw "ignored DSL continuation after successful child"
  -- A real false response disables the next call in the model. Even if
  -- the machine executes it and runs out of gas, that prefix is not valid.
  let wrong := entry parent (store ++ [0x5f,0x5f,0x52,0x60,32,0x5f,0xf3])
  let some bad := FrameReplay.run wrong f | throw "missing alternate branch"
  unless QueryBudget.rolledBack true wrong f bad.result bad.children bad.writes do
    throw "expected real exhaustion on alternate branch"
  let .error "unexpected child at index 1" := replay (model "check") layout wrong f bad
    | throw "ignored false response"
  let fake := FrameReplay.Node.frame start child {answer with exit := .returned (EVM.write 32 0)} [] w
  if (visit f {r with children := [(.call 0,fake),other]}).toOption.isSome then
    throw "accepted altered child"
  if (visit f {r with children := [],result := {r.result with observed := []}}).toOption.isSome then
    throw "accepted missing children"
  if (visit f {r with result := {r.result with pending := answer.pending}}).toOption.isSome then
    throw "accepted unrolled child write"
  let retry := {f with gas := 100000}
  let some ok := FrameReplay.run j retry | throw "missing retry"
  if !ok.result.exit.success || ok.children.length != 3 then throw "missing third child"
  if (← visit retry ok) != [(22,[(.scalar "ready",1)])] then throw "missing committed state"

private def fault (code : Bytes) (static : Bool) : Bool := Id.run do
  let f := frame "fire()" 4 static
  let j := entry code
  let some r := FrameReplay.run j f | return false
  return r.result.exit == .exception && (replay (model "check") layout j f r).toOption.isSome

#guard (model "check").valid
#guard market.toOption.isSome
#guard series.toOption.isSome
#guard fault [0x5f,0x5f,0x5d] false
#guard !fault [0x5f,0x5f,0x5d] true
#guard !fault [0x50] false
#guard !fault [0xfe] false
end FormalEVM.TestServiceBudget
