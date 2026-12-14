import FormalEVM.DSL.LP.Source
import FormalEVM.DSL.LP.Execution
import FormalEVM.DSL.Source.Json
import FormalEVM.DSL.TokenSource
import FormalEVM.DSL.PoolSource
import FormalEVM.DSL.CellSource
import FormalEVM.DSL.Inventory.Source

open FormalEVM.DSL

#print axioms LP.translated
#print axioms LP.view_output
#print axioms LP.view_iff
#print axioms LP.transfer_iff
#print axioms LP.approve_iff
#print axioms LP.transferFrom_iff

private def bytes (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat

private def load (name : String) : IO (List Nat) := do
  return (← IO.FS.readBinFile ("examples/" ++ name ++ ".fem")).data.toList.map UInt8.toNat

private def readResult {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

private def ensure (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

private def invalid (s : String) (i : Source.Imports := {}) : IO Unit :=
  ensure (Source.parse (bytes s) i).toOption.isNone ("unexpected success for " ++ s)

private def checkLP : IO Unit := do
  let raw ← load "historical/LiquidityToken"
  ensure (raw == LP.raw) "LP source changed. Rebuild FormalEVM.DSL.LP.Source"
  let p ← readResult (Source.parse raw)
  ensure (p == LP.program) "LP AST or metadata mismatch"
  let abi ← readResult p.abiJson.getArr?
  ensure (abi.size == 11) "expected nine methods and two events"
  for f in p.contract.methods, j in abi do
    let outputs ← readResult ((j.getObjVal? "outputs").bind Lean.Json.getArr?)
    ensure (outputs.size == 1) f.name
    let some first := outputs[0]? | throw (IO.userError f.name)
    let ty ← readResult ((first.getObjVal? "type").bind Lean.Json.getStr?)
    let expected := match f.name with
      | "name" | "symbol" => "bytes32"
      | "approve" | "transfer" | "transferFrom" => "bool"
      | _ => "uint256"
    ensure (ty == expected) f.name
  let s ← IO.FS.readFile "examples/historical/LiquidityToken.fem"
  let sameWord := s.replace "bytes32(\"Uniswap V1\")" (toString LP.nameWord)
  let altered ← readResult (Source.parse (bytes sameWord))
  ensure (altered.contract == p.contract && altered != p) "lost nominal ABI type"
  for (a,b) in [("src.units = ?","src.units += amount"),
      ("Provider(msg.sender)","Provider(zero)"),("limit(owner, spender)","limit(spender, owner)"),
      ("require amount <=","require amount <"),("emit Transfer(owner, to","emit Transfer(to, owner")] do
    let changed := s.replace a b
    ensure ((Source.parse (bytes changed)).toOption != some p) ("mutation accepted " ++ a)
  for (a,b) in [("Uniswap V1","012345678901234567890123456789012"),
      ("owner: Provider","owner: address"),("src.units = ?","amount = 1"),
      ("let sender =","let amount ="),("owner.units","owner.missing"),
      ("sum(Provider.units)","sum(Unknown.units)"),("event Approval","event Transfer"),
      ("Provider(msg.sender)","Unknown(msg.sender)")] do
    invalid (s.replace a b)
  invalid (s ++ "\n#eval IO.println 7")
  invalid (s ++ "\ncontract Extra {}")
  invalid (s ++ "\nimport Something")
  ensure (Source.parse (raw ++ [256])).toOption.isNone "out of range byte"

private def checkDeclarations : IO Unit := do
  let policy := "contract Desk {
    entity Holder(owner: address) { credit: Nat }
    entity Merchant(owner: address) { received: Nat }
    relation quota(Holder, Merchant): Nat
    state a, b: address
    const one = 1
    constructor() { a = msg.sender }
    external view current(h: Holder, m: Merchant) = quota(h, m)
    external give(m: Merchant) {
      let h = Holder(msg.sender)
      quota(h, m) += one
    }
  }"
  let p ← readResult (Source.parse (bytes policy))
  ensure (p.contract.addresses == ["a","b"] && p.contract.relations == ["quota"])
    "wrong declaration types"
  for (a,b) in [("quota(h, m)","quota(m, h)"),("credit: Nat","received: Nat"),
      ("const one = 1","const one = 1 / 0"),("const one = 1","const one = a"),
      ("quota(h, m) += one","let n = quota(h, m) n += one"),
      ("constructor()", "constructor() {} constructor()")] do
    invalid (policy.replace a b)
  let transfer := "contract Router {
    endpoint Money using Payment
    links distinct { a: Money b: Money }
    external settle(n: Nat) { require call a.send(b, n) }
  }"
  let api : Interface := ⟨[⟨"send",[.address,.uint],.bool,.nonpayable⟩],[],[]⟩
  let i : Source.Imports := {interfaces := [("Payment",api)],links := [("b",0),("a",3)]}
  for (suffix,dep) in [("",Dependency.abi),(" assumed P",.assumed "P"),(" certified P",.certified "P")] do
    let src := transfer.replace "using Payment" ("using Payment" ++ suffix)
    let p ← readResult (Source.parse (bytes src) i)
    let some m := p.contract.method "settle" | throw (IO.userError "missing method")
    let ⟨[],.call e⟩ :: _ := m.body | throw (IO.userError "missing interaction")
    ensure (e.dependency == dep && e.target == .addr 3 && e.args == [.addr 0,.arg 0])
      "changed dependency or address by link order"
  invalid transfer
  invalid transfer {i with interfaces := i.interfaces ++ i.interfaces}
  for bad in [[("a",3),("b",3)],[("a",4),("b",2^160)],[("a",3),("a",4)],
      [("a",3)],[("a",3),("b",4),("c",5)]] do
    invalid transfer {i with links := bad}
  invalid (transfer.replace "a.send" "b.missing") i

private def checkProfiles : IO Unit := do
  let i : Source.Imports := {interfaces := [("TokenABI",Standard.TokenABI)]}
  let token ← load "tokens/OpenToken"
  ensure ((← readResult (Source.parse token i)).contract == (← readResult (TokenSource.parse token)))
    "typed token mismatch"
  let lib ← load "libraries/PoolMath"
  ensure ((← readResult (Source.parse lib)).contract == (← readResult (BinarySource.parse lib)))
    "library mismatch"
  for name in ["cells/Sample","cells/CheckedSum","accounts/SampleAccount",
      "accounts/CheckedAccount","accounts/MixedAccount","accounts/SumAccount"] do
    let raw ← load name
    ensure ((← readResult (Source.parse raw)).contract == (← readResult (CellSource.parse raw))) name
  let inv ← load "inventory/Inventory"
  let p ← readResult (Source.parse inv)
  let (expected,_) ← readResult (Inventory.declarations inv)
  -- Inventory appends a trailing +0 when it derives the invariant.
  ensure ({p.contract with invariants := expected.invariants} == expected &&
    p.contract.invariants == [.holds (.eq (.add (.scalar "left") (.scalar "right")) (.lit 100))])
    "inventory body or invariant mismatch"
  for name in ["FullV1","FullLiquidity","FeeV1","FeeLiquidity","FullStable"] do
    let raw ← load ("pools/projects/" ++ name)
    let body := raw.drop (PoolSource.deployment raw).length
    let links := if name == "FullStable" then
      [("pool",256),("coinA",30),("coinB",40),("coinC",50)]
    else [("pool",256),("assetA",30),("assetB",40)]
    let expected ← readResult (PoolSource.parse raw (links.map Prod.snd))
    ensure ((← readResult (Source.parse body {i with links})) == ⟨expected,[]⟩) name

def main : IO Unit := do
  checkLP
  checkDeclarations
  checkProfiles
  IO.println "LP source bytes, ABI, edits, typed entities, independent link order and adapter checks passed"
