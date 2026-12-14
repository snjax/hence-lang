import FormalEVM.DSL.Exchange.Source
import FormalEVM.DSL.Exchange.Setup
import FormalEVM.DSL.Exchange.Ledger
import FormalEVM.DSL.Exchange.Quote

open FormalEVM.DSL

#print axioms Exchange.translated
#print axioms Exchange.ledger
#print axioms Exchange.invariant_iff
#print axioms Exchange.Valid.inject
#print axioms Exchange.setup_iff
#print axioms Exchange.no_second_setup
#print axioms Exchange.view_iff
#print axioms Exchange.view_live_iff
#print axioms Exchange.transfer_iff
#print axioms Exchange.approve_iff
#print axioms Exchange.transferFrom_iff
#print axioms Exchange.factoryAddress_iff
#print axioms Exchange.tokenAddress_iff
#print axioms Exchange.quote_iff
#print axioms Exchange.quote_ambient

private def bytes (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat

private def ensure (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

private def sourceChecks : IO Unit := do
  let lp ← IO.FS.readFile "examples/historical/LiquidityToken.fem"
  let s ← IO.FS.readFile "examples/historical/Exchange.fem"
  let i := Exchange.imports
  ensure (bytes lp == LP.raw && bytes s == Exchange.raw) "source bytes changed"
  ensure ((Source.parse (bytes s) i).toOption == some Exchange.program) "wrong combined model"
  ensure (Exchange.contract.methods.length == 16) "expected sixteen ABI methods"
  ensure (Exchange.contract.methods.all fun m =>
    (Exchange.program.output m.toSignature == "bytes32") == ["name","symbol"].contains m.name)
    "lost fixed-width ABI metadata"
  let invalid := fun (text : String) (imports : Source.Imports) =>
    ensure (Source.parse (bytes text) imports).toOption.isNone ("invalid declaration accepted\n" ++ text)
  invalid s {i with ambient := false}
  invalid s {i with base := none}
  invalid s {i with interfaces := []}
  invalid s {i with base := some (bytes (lp ++ "\n#eval IO.println 1"))}
  invalid s {i with base := some (bytes (lp.replace "state shares: Nat"
    "state shares: Nat constructor() { shares = 1 }"))}
  invalid (s ++ "\n#eval IO.println 1") i
  for (before,after) in [("name, symbol, decimals","name, bad, decimals"),
      ("name, symbol, decimals","name, symbol, name"),("tokenName = bytes32","tokenName += bytes32"),
      ("tokenDecimals = 18","tokenDecimals = bytes32(\"18\")"),
      ("then 0 else 18","then 0 else bytes32(\"18\")"),
      ("state token: Asset","state token: address"),
      ("call token.balanceOf(self)","call token.transfer(self, amount)"),
      ("require amount > 0","tokenDecimals = 7"),
      ("factory = msg.sender","self = msg.sender"),
      ("tokenDecimals = 18","msg.value = 18"),
      ("tokenDecimals = 18","self.balance = 18"),
      ("tokenDecimals = 18","block.timestamp = 18")] do
    invalid (s.replace before after) i
  for (before,after) in [("msg.sender","asset"),("asset != zero","asset == zero"),
      ("token = asset","token = msg.sender"),("call token.balanceOf(self)","call token.balanceOf(msg.sender)"),
      ("997","995"),(" / denominator + 1"," / denominator"),("n < y","n <= y"),
      ("self.balance","msg.value"),("token == zero then 0","token != zero then 0")] do
    let p := (Source.parse (bytes (s.replace before after)) i).toOption
    ensure (p.isSome && p != some Exchange.program) ("undetected change to " ++ before)
  let changed := some (bytes (lp.replace "amount <=" "amount <"))
  ensure ((Source.parse (bytes s) {i with base := changed}).toOption != some Exchange.program)
    "base mutation missing from the full contract"
  let f := "contract FrameTest { external view now_() = block.timestamp external view paid() = msg.value }"
  let some p := (Source.parse (bytes f) {ambient := true}).toOption | throw (IO.userError f)
  ensure (p.contract.methods.map (·.result) == [.scalar "$timestamp",.scalar "$value"])
    "frame bindings changed"

open FormalEVM.DSL.Exchange

private def replay (s : State) (d : Direction) (e : Exact) (n : Nat)
    (rs : List Reply) (expected : Option Outcome) : IO Unit := do
  let some m := contract.method (quoteName d e) | throw (IO.userError "missing method")
  for static in [false,true] do
    let actual := m.execute {args := [n],sender := 15,read := s,static} rs
    ensure (actual == expected.map (fun o => Plan.mk o [])) ("unexpected result " ++ reprStr actual)

private def quoteChecks : IO Unit := do
  let a : Ambient := {self := 90,balance := 1000}
  let s := a.inject (installed empty 12 34)
  let ok := Reply.returned 3000
  let queried := fun reply result => some (Outcome.mk result
    [.call 34 ⟨"balanceOf",[.address],.uint,.view⟩ [90] .abi .closed reply])
  replay s .ethToToken .input 1000 [ok] (queried ok (.success 1497))
  replay s .tokenToEth .input 1000 [ok] (queried ok (.success 249))
  replay s .ethToToken .output 1000 [ok] (queried ok (.success 502))
  replay s .tokenToEth .output 500 [ok] (queried ok (.success 3010))
  -- Exact division still adds one in the historical output method.
  let s' := replace s (.scalar "$balance") 997
  replay s' .ethToToken .output 1500 [ok] (queried ok (.success 1001))
  replay s .ethToToken .input (2^255) [ok] (queried ok (.failure .empty))
  replay s .ethToToken .output 3000 [ok] (queried ok (.failure .empty))
  for d in [Direction.ethToToken,.tokenToEth] do
    for e in [Exact.input,.output] do
      replay s d e 0 [] (some ⟨.failure .empty,[]⟩)
      replay s d e 0 [ok] none
      replay s d e 1 [] none
      replay s d e 1 [ok,ok] none
      for r in [Reply.reverted,.malformed,.returned 0,.returned (2^256)] do
        replay s d e 1 [r] (queried r (.failure .empty))

def main : IO Unit := do
  sourceChecks
  quoteChecks
  IO.println "Two exact files, frame bindings, setup metadata, inherited methods and quote traces checked"
