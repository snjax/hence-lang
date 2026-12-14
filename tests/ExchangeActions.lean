import FormalEVM.DSL.Exchange.Extended
import FormalEVM.DSL.Exchange.Setup
import FormalEVM.DSL.LP.Issue
import FormalEVM.DSL.Service.Isolation
import FormalEVM.DSL.Service.Json

open FormalEVM.DSL
open FormalEVM.DSL.Exchange.Full
open FormalEVM.DSL.Service

#print axioms translated
#print axioms valid
#print axioms inherited
#print axioms quote_iff
#print axioms abi_shape
#print axioms Service.Program.receive_iff
#print axioms Service.Program.miss
#print axioms Service.Program.failure
#print axioms Service.Network.Edge.service_iff
#print axioms Service.Network.Edge.blocked
#print axioms Service.Network.Edge.rollback
#print axioms Service.Network.Edge.static
#print axioms Service.Network.Trace.isolated
#print axioms Service.Origin.live

private def ensure (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

private def bytes (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def sources : IO Unit := do
  let text ← IO.FS.readFile "examples/historical/ExchangeActions.fem"
  ensure (bytes text == raw) "service source changed"
  ensure ((Service.parse raw imports).toOption == some program) "program changed"
  ensure (program.abiJson.getArr?.toOption.map (·.size) == some 41) "34 methods + receive + 6 events"
  let invalid := fun (s : String) (i : Service.Imports) =>
    ensure (Service.parse (bytes s) i).toOption.isNone "invalid service accepted"
  invalid text {imports with payable := []}
  invalid text {imports with interfaces := []}
  invalid (text ++ "#eval IO.println 1") imports
  for (before,after) in [("self.balance - msg.value","self.balance - msg.sender"),
      ("extend Exchange", "extend Other"),("return minted","return (minted, minted)"),
      ("if shares > 0","if msg.sender > 0"),("receive()","receive(x: Nat)"),
      ("let peer: Peer = target","let peer: Peer = sold"),
      ("send(recipient, eth)","send(eth, recipient)"),
      ("send(msg.sender, eth)","send(msg.sender, true)"),
      ("= call peer.getEthToTokenOutputPrice(bought)","= call peer.getEthToTokenOutputPrice(bought) value 1"),
      ("value eth","value recipient"),("require call token.transfer(recipient, tokens)","require call token.balanceOf(recipient)"),
      ("external payable addLiquidity","external payable setup"),
      ("ethInput(1, block.timestamp, msg.sender)","return ethInput(1, block.timestamp, msg.sender)")] do
    let s := text.replace before after
    ensure (s != text) ("missing test fragment " ++ before)
    invalid s imports
  for (before,after) in [("require deadline > block.timestamp", "require deadline >= block.timestamp"),
      ("send(msg.sender, refund)", "send(recipient, refund)"),
      ("return (eth, tokens)", "return (tokens, eth)"),("value eth","value sold"),
      ("recipient != self","recipient == self"),("msg.value * reserve / eth + 1","msg.value * reserve / eth"),
      ("external payable addLiquidity","external addLiquidity")] do
    let alt := (Service.parse (bytes (text.replace before after)) imports).toOption
    ensure (alt.isSome && alt != some program) ("undetected or ill-typed mutation " ++ before)
  let base ← IO.FS.readFile "examples/historical/Exchange.fem"
  let alt := (Service.parse raw {imports with source := bytes (base.replace "997" "995")}).toOption
  ensure (alt.isSome && alt.map (·.methods) != some program.methods) "base transition not inlined"

private def deployed := Exchange.installed empty 50 34
private def pool := LP.mint deployed 15 100

private def run (f : String) (args : List Nat) (rs : List Answer)
    (value := 0) (s := pool) (static := false) (available := 1000) : Option Service.Plan :=
  let target := if f == "" then Target.empty else .named f
  program.execute target {self := 90, timestamp := 9, value, balance := available+value}
    {sender := 15,args,static,read := s} rs

private def ret (n : Nat) : Answer := .abi (.returned n)
private def ok := ret 1
private def sent : Answer := .send true [0,255,9]
private def reserve := ret 3000

private def calls (p : Service.Plan) : List (Nat × Nat × String × List Nat) :=
  p.trace.filterMap fun
    | .call (.abi t n m xs _ _) _ => some (t,n,m.name,xs)
    | .call (.send t n) _ => some (t,n,"send",[])
    | _ => none

private def check (f : String) (p : Option Service.Plan) (expected : Return) : IO Service.Plan := do
  let some p := p | throw (IO.userError (f ++ " rejected the witness"))
  ensure (p.result == expected) (f ++ " gave " ++ reprStr p)
  return p

private def liquidity : IO Unit := do
  let deposit := 1000000000
  let add := "addLiquidity"
  let seed ← check add (run add [23,700,10] [ret 90,ok] deposit deployed) (.success [deposit+1000])
  ensure (seed.updates == [.assign (.scalar "shares") (deposit+1000),
    .assign (.field "units" 15) (deposit+1000)] && calls seed ==
    [(50,0,"getExchange",[34]), (34,0,"transferFrom",[15,90,700])]) "initial mint"
  let issue ← check add (run add [10,301,10] [reserve,ok] 100) (.success [10])
  ensure (issue.updates == [.credit (.field "units" 15) 10,.credit (.scalar "shares") 10] &&
    calls issue == [(34,0,"balanceOf",[90]),(34,0,"transferFrom",[15,90,301])]) "proportional mint"
  let _ ← check add (run add [10,300,10] [reserve] 100) (.failure .empty)
  let _ ← check add (run add [10,301,10] [reserve] 100 pool true) (.failure .staticViolation)
  let _ ← check add (run add [10,301,9] [] 100) (.failure .empty)
  let remove := "removeLiquidity"
  let burn ← check remove (run remove [50,500,1500,10] [reserve,sent,ok]) (.success [500,1500])
  ensure (burn.updates == [.debit (.field "units" 15) 50,.debit (.scalar "shares") 50] &&
    calls burn == [(34,0,"balanceOf",[90]),(15,500,"send",[]),(34,0,"transfer",[15,1500])]) "burn"
  let _ ← check remove (run remove [50,1,1,10] [reserve,.send false [255]]) (.failure .empty)
  let _ ← check remove (run remove [50,1,1,10] [reserve,sent,ret 0]) (.failure .empty)
  let _ ← check remove (run remove [50,1,1,10] [] 1) (.failure .empty)
  ensure ((run remove [50,1,1,10] [reserve,ok,ok]).isNone) "ABI response confused with native send"

private def trades : IO Unit := do
  let fallback ← check "receive" (run "" [] [reserve,ok] 1000) (.success [])
  ensure (calls fallback == [(34,0,"balanceOf",[90]),(34,0,"transfer",[15,1497])]) "wrong fallback"
  for transfer in [false,true] do
    let suffix := if transfer then "Transfer" else "Swap"
    let extra := if transfer then [17] else []
    let dest := if transfer then 17 else 15
    let a := "ethToToken" ++ suffix
    let buy ← check a (run (a ++ "Input") ([1497,9] ++ extra) [reserve,ok] 1000) (.success [1497])
    ensure (calls buy == [(34,0,"balanceOf",[90]),(34,0,"transfer",[dest,1497])]) "wrong purchase"
    let buy ← check a (run (a ++ "Output") ([1000,9] ++ extra) [reserve,sent,ok] 1000) (.success [502])
    ensure (calls buy == [(34,0,"balanceOf",[90]),(15,498,"send",[]),(34,0,"transfer",[dest,1000])])
      "refund goes to buyer"
    let _ ← check a (run (a ++ "Output") ([1000,9] ++ extra) [reserve,ok] 502) (.success [502])
    let b := "tokenToEth" ++ suffix
    let sell ← check b (run (b ++ "Input") ([3000,499,9] ++ extra) [reserve,sent,ok]) (.success [499])
    ensure (calls sell == [(34,0,"balanceOf",[90]),(dest,499,"send",[]),(34,0,"transferFrom",[15,90,3000])])
      "wrong redemption order"
    let _ ← check b (run (b ++ "Output") ([500,3010,9] ++ extra) [reserve,sent,ok]) (.success [3010])
    for factory in [false,true] do
      let c := (if factory then "tokenToToken" else "tokenToExchange") ++ suffix
      let replies := if factory then [ret 91] else []
      let ending := extra ++ [if factory then 35 else 91]
      let lookup := if factory then [(50,0,"getExchange",[35])] else []
      let x ← check c (run (c ++ "Input") ([3000,1,499,9] ++ ending)
        (replies ++ [reserve,ok,ret 200])) (.success [200])
      ensure (calls x == lookup ++ [(34,0,"balanceOf",[90]), (34,0,"transferFrom",[15,90,3000]),
        (91,499,"ethToTokenTransferInput",[1,9,dest])]) "wrong route input"
      let y ← check c (run (c ++ "Output") ([1000,3010,500,9] ++ ending)
        (replies ++ [ret 500,reserve,ok,ret 500])) (.success [3010])
      ensure (calls y == lookup ++ [(91,0,"getEthToTokenOutputPrice",[1000]),(34,0,"balanceOf",[90]),
        (34,0,"transferFrom",[15,90,3010]),(91,500,"ethToTokenTransferOutput",[1000,9,dest])])
        "wrong route output"
  let _ ← check "zero" (run "ethToTokenTransferInput" [1,10,0] [] 1000) (.failure .empty)
  let _ ← check "self" (run "tokenToExchangeTransferInput" [1,1,1,10,90,91] []) (.failure .empty)
  let _ ← check "expired" (run "tokenToTokenSwapInput" [1,1,1,0,35] [ret 91]) (.failure .empty)
  let _ ← check "static" (run "tokenToEthSwapInput" [3000,1,10] [reserve] 0 pool true) (.failure .staticViolation)
  let _ ← check "missing price" (run "tokenToEthSwapInput" [3000,1,10] [.abi .malformed]) (.failure .empty)
  ensure ((run "" [] [reserve] 1000).isNone && (run "" [] [reserve,ok,ok] 1000).isNone) "incomplete trace"

private def dispatch : IO Unit := do
  let sel := fun (s : String) => if s == "tokenAddress()" then 1 else 2
  ensure (program.route sel [] == (.empty,[]) &&
    program.route sel [0,0,0,1] == (.named "tokenAddress",[]) &&
    program.route sel [0,0,0,1,17] == (.named "tokenAddress",[])) "wrong method"
  for data in [[0],[0,0],[0,0,0],[0,0,0,2],[0,0,0,3],[0,0,0,1,256]] do
    ensure (program.route sel data == (.invalid,[])) "bad or ambiguous request reached a method"

def main : IO Unit := do
  sources
  dispatch
  liquidity
  trades
  IO.println "ExchangeActions 34 named methods + receive, checked all 18 extensions and native/ABI call order"
