import Hence.Core.Spec.Source
import Hence.Core.Spec.Keys

/-! `Spec.keyed` accepts a specification only if every key that a method writes has its type. The language gives each key a
type, so a source always passes. The second specification is one that no source gives: its key is any number. -/
open Hence.Core Hence.Core.Spec

private def source := "contract Fees {
  enum Coin { Gold, Silver, Copper }
  state fee: UInt[Coin]
  state last: Coin
  relation given(address, Coin): UInt
  external put(c: Coin, n: UInt) {
    let d = if n > 7 then c else last
    fee[d] = n
    last = d
    given(caller, d) += n
  }
}"

private def loosened (p : Hence.Core.Spec) : Hence.Core.Spec := {p with
  methods := p.methods.map fun m => {m with inputs := m.inputs.map fun s => {s with ty := .uint, wire := .uint 256}}}

/-- A key of a table with two keys, but only one of them given. -/
private def short (p : Hence.Core.Spec) : Hence.Core.Spec := {p with
  tables := p.tables.map fun t => {t with keys := t.keys.take 1}}

/-- A table that the specification does not have. -/
private def strange (p : Hence.Core.Spec) : Hence.Core.Spec := {p with
  tables := p.tables.map fun t => if t.name == "last" then {t with name := "other"} else t}

#eval show IO Unit from do
  let .ok v := Spec.version source | throw (IO.userError "the source is not read")
  let p := v.host
  for (what,q,right) in [("the source",p,true),("a free key",loosened p,false),("a missing key",short p,false),("a strange table",strange p,false)] do
    unless q.keyed == right do throw (IO.userError s!"{what}: {q.keyed}")

/-! A field that takes over a table has room for its keys if every key of the old types is one of the new types. -/
#eval show IO Unit from do
  for (old,new,right) in [([Ty.index 3],[Ty.index 3],true),([.index 3],[.index 5],true),([.index 3],[.index 2],false),
      ([.word 8],[.address],true),([.address],[.word 8],false),([.word 256],[.bytes32],true),([.bytes32],[.word 255],false),
      ([.address,.index 3],[.address,.index 2],false),([.address,.index 3],[.address],false),([],[.bool],false),([],[],true)] do
    unless roomier old new == right do throw (IO.userError s!"{repr old} to {repr new}: {!right}")
