import Hence.Core.Refute.Search
import Hence.Core.Spec.Export
import Lean.Data.Json

/-!
Tells a counterexample in the words of the source: who calls which method with which arguments, what everybody has
before and after, and the lines. Addresses get names. A token is named after the field that holds it.
-/
namespace Hence.Core.Refute
open Lean Spec

/-- The names of addresses in a report. -/
abbrev Names := List (Nat × String)

def Names.of (ns : Names) (a : Nat) : String := (ns.lookup a).getD (toString a)

def Story.last' (t : Story) : Store := Story.last t.first t.entries

/-- The names of the parts of the arguments. Those of a list or a record have the same name, so they get numbers. -/
def slotNames (xs : List Slot) : List String := xs.zipIdx.map fun (s,i) =>
  if (xs.filter (·.name == s.name)).length ≤ 1 then s.name else s!"{s.name}[{((xs.take i).filter (·.name == s.name)).length}]"

/-- Fields that hold an address, and arguments of the constructor. -/
def fieldNames (p : Core.Spec) (t : Story) : Names :=
  let fields := p.tables.flatMap fun (x : Spec.Table) =>
    if x.value != .address || x.keys.contains .address then [] else
    t.last'.reverse.filterMap fun ((f,ks),v) =>
      if f != x.name || v = 0 || t.last'.state f ks != v then none
      else some (v,if ks.isEmpty then f else s!"{f}[{", ".intercalate (ks.map toString)}]")
  let args := ((flat p.creation.inputs).zip (slotNames (flat p.creation.inputs))).zip t.args |>.filterMap fun ((s,x),v) =>
    if s.ty == .address && v != 0 then some (v,x) else none
  fields ++ args

/-- `stands` are names that the statement itself has for somebody. -/
def Story.names (p : Core.Spec) (t : Story) (stands : Names) : Names := Id.run do
  let senders := (t.entries.flatMap (·.senders) ++ [t.creator.sender]).eraseDups
  let mut out : Names := [(t.creator.self,p.name)]
  for (a,x) in stands do
    if senders.contains a && (out.lookup a).isNone then out := out ++ [(a,x)]
  let mut free := ["Alice","Bob","Carol","Dave","Eve"].filter fun x => !stands.any (·.2 == x)
  for a in senders do
    if (out.lookup a).isSome then continue
    out := out ++ [(a,free.headD s!"account {a}")]
    free := free.tail
  for (a,x) in fieldNames p t do
    if (out.lookup a).isNone then out := out ++ [(a,x)]
  return out

/-- Amounts that move in one entry, in their order: asset, from, to, amount. Ether is the asset zero. -/
def Entry.moves (e : Entry) : List (Nat × Nat × Nat × Nat) :=
  let ether (a b v : Nat) := if v = 0 then [] else [(0,a,b,v)]
  let one (self : Nat) (x : Heard) : List (Nat × Nat × Nat × Nat) := match x.request with
    | .send a v => ether self a v
    | .call a v sig args _ => ether self a v ++ match sig.name, args with
      | "transfer", [b,n] => [(a,self,b,n)]
      | "transferFrom", [b,c,n] => [(a,b,c,n)]
      | _, _ => []
    | _ => []
  ether e.ctx.sender e.ctx.self e.ctx.value ++ e.calls.zipIdx.flatMap fun (x,i) => one e.ctx.self x ++
    (e.inside[i]?.getD []).flatMap fun d => ether d.ctx.sender d.ctx.self d.ctx.value ++ d.calls.flatMap (one d.ctx.self)

/-- What somebody has of an asset before the call `since + 1`, or before the creation if this is 0, and at the end. At the start
everybody has exactly what all payments take. -/
def Story.wealth (t : Story) (asset who : Nat) (since : Nat := 0) : Nat × Nat := Id.run do
  let start : Entry := {ctx := t.creator, input := .plain, store := [], after := []}
  let mut now : Int := 0
  let mut low : Int := 0
  let mut before : Int := 0
  for (e,i) in (start :: t.entries).zipIdx do
    if since ≠ 0 && i = since + 1 then before := now
    for (a,b,c,n) in e.moves do
      if a ≠ asset then continue
      if b = who then now := now-n
      low := min low now
      if c = who then now := now+n
  return ((before-low).toNat,(now-low).toNat)

/-- One line of the table of balances: whose, of what, before and after. -/
structure Balance where
  who : String
  what : String
  before : Nat
  after : Nat

def ethers : Names := [(0,"ether")]

def Story.balances (p : Core.Spec) (t : Story) (ns : Names) (since : Nat := 0) : List Balance := Id.run do
  let moved := (t.entries.drop since).flatMap (·.moves) |>.map (·.1) |>.eraseDups
  let assets := (if since = 0 && t.creator.value ≠ 0 && !moved.contains 0 then [0] else []) ++ moved
  let first := last t.first (t.entries.take since)
  let people := (t.entries.flatMap (·.senders) ++ [t.creator.sender]).eraseDups
  let mut out := []
  for who in people ++ [t.creator.self] do
    for a in assets do
      let (x,y) := t.wealth a who since
      if x ≠ 0 || y ≠ 0 then out := out ++ [⟨ns.of who,(ethers ++ ns).of a,x,y⟩]
    -- What the contract itself keeps for somebody.
    for f in p.tables do
      if f.keys == [.address] && f.value != .address then
        let (x,y) := (first.state f.name [who],t.last'.state f.name [who])
        if x ≠ 0 || y ≠ 0 then out := out ++ [⟨ns.of who,f.name,x,y⟩]
  return out

/-- One transaction for a reader. -/
structure Told where
  who : String
  method : String
  /-- The arguments with their names. -/
  args : List (String × String)
  value : Nat
  time : Nat
  /-- The line of the method in the joined source. -/
  line : Nat
  results : List Nat
  /-- What other contracts answered, except to payments: contract, method and answers. -/
  answers : List (String × String × List Nat)
  /-- So many equal calls in a row, told as one, with the results of the last one. -/
  times : Nat := 1
  /-- Whether all of them had the same results. -/
  alike : Bool := true
  /-- It came in while the call above it was waiting. -/
  inner : Bool := false

/-- Four equal calls or more, one after the other, become one row. -/
def Told.joined (xs : List Told) : List Told := Id.run do
  let same (x y : Told) : Bool := x.who == y.who && x.method == y.method && x.args == y.args && x.value == y.value && x.time == y.time && x.answers == y.answers && !x.inner && !y.inner
  let mut out : Array (Array Told) := #[]
  for x in xs do
    match out.back? with
    | some row => if (row.back?.map (same x)).getD false then out := out.pop.push (row.push x) else out := out.push #[x]
    | none => out := out.push #[x]
  return out.toList.flatMap fun row => match row.back? with
    | some x => if row.size < 4 then row.toList else [{x with times := row.size, alike := row.all (·.results == x.results)}]
    | none => []

def shown (ns : Names) (s : Slot) (n : Nat) : String :=
  if s.ty == .address then ns.of n else if s.ty == .bool then (if n = 0 then "false" else "true") else toString n

def heard (ns : Names) (xs : List Heard) : List (String × String × List Nat) := xs.filterMap fun x => match x.request, x.reply with
  | .call a _ sig _ _, .returned vs => if tokenMethods.contains sig.name || vs.isEmpty then none else some (ns.of a,sig.name,vs)
  | _, _ => none

def named (m : Method) (ns : Names) (args : List Nat) : List (String × String) :=
  (((flat m.inputs).zip (slotNames (flat m.inputs))).zip args).map fun ((s,x),n) => (x,shown ns s n)

def Story.told (p : Core.Spec) (t : Story) (ns : Names) : List Told := Told.joined <|
  ⟨ns.of t.creator.sender,"constructor",named p.creation ns t.args,t.creator.value,t.creator.time,p.creation.line,[],[],1,true,false⟩ ::
  t.entries.flatMap fun e => one e.toStep false :: e.inside.flatten.map (one · true)
where one (e : Step) (inner : Bool) : Told :=
  let (m,args) : Option Method × List Nat := match e.input with
    | .method s args => (p.methods.find? (Method.canonical · == s),args)
    | _ => (p.receive,[])
  ⟨ns.of e.ctx.sender,(m.map Method.name).getD "a payment",(m.map (named · ns args)).getD [],e.ctx.value,e.ctx.time,(m.map Method.line).getD 0,
    e.values,heard ns e.calls,1,true,inner⟩

/-- A statement that is false, with the history that shows it. -/
structure Counterexample where
  contract : String
  story : Story
  /-- What the statement's own variables stand for. -/
  stands : List (String × String)
  calls : List Told
  balances : List Balance
  /-- The balances count from the end of this call, like the claim. -/
  since : Nat := 0
  /-- The contract or the history depends on the block time. -/
  dated : Bool := false
  /-- The part of the statement that is false, and what its two sides are here. -/
  claim : String
  sides : Option (Int × Int)
  /-- The same in words, if the claim has a form that is known. -/
  plain : Option String := none
  /-- The line of the source that these calls break, if it is an invariant. -/
  rule : Option Nat := none

/-- Whether a reader has to know the block times. -/
def Story.dated (p : Core.Spec) (t : Story) : Bool := t.entries.any (·.ctx.time != t.creator.time) || usesTime p

def Counterexample.broken (x : Counterexample) : String :=
  if let some w := x.plain then w else
  s!"{x.claim}" ++ match x.sides with | some (a,b) => s!", but here the left side is {a} and the right side {b}" | none => " does not hold"

/-- What the history takes besides the calls: whether another contract has to answer something that the search chose. The
tokens are honest in every search, see `token`. -/
def Counterexample.needs (x : Counterexample) : String :=
  match (x.calls.flatMap (·.answers)).map (fun (a,m,_) => s!"{a}.{m}") |>.eraseDups with
  | [] => "honest tokens are enough"
  | xs => s!"it takes certain answers of {", ".intercalate xs}. The tokens are honest"

def Counterexample.text (x : Counterexample) : String := Id.run do
  let mut out := #[]
  unless x.stands.isEmpty do out := out.push s!"  for {", ".intercalate (x.stands.map fun (n,v) => s!"{n} = {v}")}"
  let mut time := x.story.creator.time
  let mut k := 0
  for c in x.calls do
    let args := ", ".intercalate (c.args.map fun (n,v) => if n.isEmpty then v else s!"{n} = {v}")
    out := out.push <| "  " ++ (if k = 0 then s!"{c.who} creates {x.contract}({args})" else if c.inner then s!"   while it waits, {c.who} calls {c.method}({args})" else if c.times = 1 then s!"{k}. {c.who} calls {c.method}({args})"
        else s!"{k} to {k+c.times-1}. {c.who} calls {c.method}({args}), {c.times} times") ++
      (if c.value = 0 then "" else s!" with {c.value} wei") ++ (if c.time > time then s!", {c.time - time} seconds later" else "") ++ (if x.dated then s!", at time {c.time}" else "") ++
      (if c.results.isEmpty then "" else if !c.alike then s!" and gets {", ".intercalate (c.results.map toString)} for the last one"
        else s!" and gets {", ".intercalate (c.results.map toString)}" ++ if c.times = 1 then "" else " each time") ++
      (if c.line = 0 then "" else s!"  (line {c.line})")
    for (a,m,vs) in c.answers.eraseDups do out := out.push s!"       {a}.{m} answers {", ".intercalate (vs.map toString)}"
    time := c.time
    unless c.inner do k := k+c.times
  unless x.balances.isEmpty do
    out := out.push (if x.since = 0 then "  before and after:" else s!"  before call {x.since + 1} and at the end:")
    for b in x.balances do out := out.push s!"    {b.who}: {b.what} {b.before} → {b.after}"
  unless x.claim.isEmpty do out := out.push s!"  broken: {x.broken}"
  return "\n".intercalate out.toList

/-- Numbers are strings, since readers of JSON lose digits. -/
def Counterexample.json (x : Counterexample) (theorem_ : String) : Json :=
  let num (n : Nat) : Json := .str (toString n)
  .mkObj [("theorem",theorem_),("contract",x.contract),("needs",x.needs),
    ("given",.arr (x.stands.map fun (n,v) => .arr #[.str n,.str v]).toArray),
    ("calls",.arr (x.calls.map fun c => .mkObj [("contract",x.contract),("caller",c.who),("method",c.method),
      ("args",.arr (c.args.map fun (n,v) => .arr #[.str n,.str v]).toArray),("value",num c.value),("times",num c.times),("inside",.bool c.inner),("time",num c.time),("line",.num c.line),
      ("results",.arr (c.results.map num).toArray),
      ("answers",.arr (c.answers.map fun (a,m,vs) => .arr #[.str a,.str m,.arr (vs.map num).toArray]).toArray)]).toArray),
    ("balances",.arr (x.balances.map fun b => .arr #[.str b.who,.str b.what,num b.before,num b.after]).toArray),("balancesSince",.num x.since),
    ("claim",x.claim),("sides",match x.sides with | some (a,b) => .arr #[.str (toString a),.str (toString b)] | none => .null),
    ("rule",match x.rule with | some n => .num n | none => .null),("broken",x.broken),("replayed",.bool true)]

end Hence.Core.Refute
