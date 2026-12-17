import FormalEVM.DSL.AtomicFactorySource
import FormalEVM.DSL.Exchange.Source
import FormalEVM.IR.FactoryABI

namespace TestAtomicFactorySource
open FormalEVM DSL DSL.AtomicFactorySource

private def source := include_str "../examples/historical/Factory.fem"
private def raw (s : String) := s.toUTF8.data.toList.map UInt8.toNat

-- Parse both files, including the base and library imports of Exchange.fem.
#guard (do
  let p ← Source.parse Exchange.raw Exchange.imports
  parseLinked (raw source) p.contract : Except String AtomicFactory.Config).toOption == some .market

private def renamed :=
  let s := (source.replace "Factory" "Venue").replace "getExchange(token: address)" "pair(key: address)"
  let s := (s.replace "getExchange" "pair").replace "token" "asset"
  let s := (s.replace "createExchange" "deploy").replace "pool" "instance"
  s.replace "setup" "initialize"

private def renamedTemplate : Contract := { Exchange.contract with
  methods := Exchange.contract.methods.map fun m =>
    if m.name == "setup" then {m with name := "initialize"} else m }

#guard (parseLinked (raw renamed) renamedTemplate).toOption == some ⟨"pair","deploy","initialize"⟩
#guard (parseLinked (raw renamed) Exchange.contract).toOption.isNone
#guard (parse (raw (renamed.replace "initialize(asset)" "initialize(key)"))).toOption.isNone
#guard (parseLinked (raw source) {Exchange.contract with name := "Other"}).toOption.isNone

-- Well-formed methods still need exactly the imported setup signature.
private def wrong (s : Method) : Bool :=
  let t : Contract := {name := "Exchange", methods := [s]}
  t.valid && (parseLinked (raw source) t).toOption.isNone
private def emptySetup : Method := {Exchange.setup with body := []}
#guard wrong {emptySetup with inputs := [.uint]}
#guard wrong {emptySetup with mutability := .view}
#guard wrong {emptySetup with output := .uint}

private def rejects (before after : String) : Bool :=
  let altered := source.replace before after
  altered != source && (parse (raw altered)).toOption.isNone

#guard rejects "import Exchange" "import Other"
#guard rejects "public state" "external view"
#guard rejects "token: address" "token: Nat"
#guard rejects "createExchange" "getExchange"
#guard rejects "token != zero &&" ""
#guard rejects "getExchange(token) == zero" "getExchange(msg.sender) == zero"
#guard rejects "== zero" "!= zero"
#guard rejects "atomic deploy" "deploy"
#guard rejects "Exchange.setup" "Other.setup"
#guard rejects "setup(token)" "setup(msg.sender)"
#guard rejects "setup(token)" "setup(token, token)"
#guard rejects "let pool" "let token"
#guard rejects "getExchange(token) = pool" "getExchange(zero) = pool"
#guard rejects "getExchange(token) = pool" "another(token) = pool"
#guard rejects "= pool" "= token"
#guard rejects "return pool" "return token"
#guard rejects "return pool" "call pool.setup(token) return pool"
#guard (parse (raw (source ++ "external another() {}"))).toOption.isNone

-- Distinct names can collide at the selector level. The IR must reject this.
#guard match (parse (raw ((source.replace "getExchange" "test24846").replace
    "createExchange" "test63680"))).toOption with
  | some cfg => !IR.FactoryABI.valid cfg
  | none => false

end TestAtomicFactorySource
