import FormalEVM.IR.Auto.Batch.ServiceLeaves
import FormalEVM.Token.Metadata
import FormalEVM.Token.Creation

namespace TestServiceLeaves
open FormalEVM World World.Execution IR.Auto.Batch LeafReplay

private def model := ServiceTrace.token 1 [101,102,303,404]

private def call (sig : String) (args : List Nat) : Frame :=
  ⟨303,303,101,0,EVM.write 4 (EVM.methodID sig) ++ args.flatMap (EVM.write 32),200000,false⟩

private def rejected {α : Type} (x : Except String α) (reason : String) : Except String Unit := do
  let .error msg := x | throw s!"accepted {reason}"
  if msg != reason then throw msg

private def exercise : Except String Unit := do
  let .created code post _ := Creation.run Token.init ⟨0,101,303,0,5000000,[]⟩
    | throw "creation failed"
  if code != Token.code then throw "runtime differs"
  let token ← create model 101 303 [] post.logs
  storage token post.current
  rejected (create model 101 303 [] []) "leaf logs differ"
  rejected (create model 102 303 [] post.logs) "leaf logs differ"
  rejected (create model 101 404 [] post.logs) "leaf logs differ"
  let name := call "name()" []
  let correct := Token.abiString "Formal Token"
  let _ ← invoke token name (.returned correct) []
  rejected (invoke token name (.returned (correct.dropLast)) []) "leaf output differs"
  rejected (invoke token name (.returned (Token.abiString "FMT")) []) "leaf output differs"
  let j := Creation.activate 303 code post {state := {}} {}
  let mut state := j
  let mut books := [(303,token)]
  let series := [name,call "symbol()" [],call "decimals()" [],call "totalSupply()" [],
    call "transfer(address,uint256)" [101,10],call "balanceOf(address)" [101],
    call "approve(address,uint256)" [102,7],call "allowance(address,address)" [101,102],
    {call "transferFrom(address,address,uint256)" [101,102,3] with sender := 102}]
  if (tags model).length != series.length then throw "selector count"
  for f in series do
    let entry := Opening.enter {} state
    let some (o,node) := LeafReplay.run entry f | throw "unsupported execution"
    if !o.exit.success then throw "unexpected token failure"
    books ← visit 10 books node
    state := o.pending
  let some result := books.lookup 303 | throw "missing instance"
  if ServiceState.read result.book (.field "balance" 101) != 10^24 - 3 ||
     ServiceState.read result.book (.field "balance" 102) != 3 ||
     ServiceState.read result.book (.relation "limit" 101 102) != 4 then throw "wrong final book"

example : exercise.toOption.isSome = true := by native_decide
end TestServiceLeaves

namespace FormalEVM.TestServiceLeaves
open World IR.Auto.Batch ProjectReplay

private def input (sig : String) (args : List Nat) :=
  EVM.write 4 (EVM.methodID sig) ++ args.flatMap (EVM.write 32)

private def tx (target : Address) (deploy : Option Nat := none)
    (data : Bytes := []) (children : List Child := []) : Transaction :=
  {deploy, sender := 101, target, input := data, limit := 100000, used := 30000,
    now := 1, result := .exception, logs := [], children}

-- Include all touched keys even on a discarded path. The nested sender is
-- 202, the top-level sender is 101. Neither the other image nor its keys belong.
private def trace := [
  tx 401 (some 1), tx 402 (some 1), tx 202 (some 0),
  tx 401 none (input "approve(address,uint256)" [300,7]),
  tx 202 none (input "balanceOf(address)" [999]) [
    ⟨.call 0,202,402,input "transferFrom(address,address,uint256)" [400,500,1],.exception⟩],
  tx 402 none (input "allowance(address,address)" [600,700]),
  tx 401 none (input "balanceOf(address)" [400])]

#guard (ServiceTrace.projectToken 1 trace).observed == [
    .relation "limit" 101 300, .field "balance" 400, .field "balance" 500,
    .relation "limit" 400 202, .relation "limit" 600 700]
#guard (ServiceTrace.projectToken 0 trace).observed == [.field "balance" 999]
#guard (ServiceTrace.projectToken 2 trace).observed.isEmpty

end FormalEVM.TestServiceLeaves
