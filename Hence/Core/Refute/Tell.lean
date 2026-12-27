import Hence.Core.Refute.Search
import Hence.Core.Refute.Quote
import Hence.Core.Spec.Export
import Hence.Core.Spec.Host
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

/-- `stands` are names that the statement itself has for somebody, and `fields` those of the contracts. -/
def namesFor (contracts : Names) (senders : List Nat) (fields stands : Names) : Names := Id.run do
  let mut out : Names := contracts
  for (a,x) in stands do
    if senders.contains a && (out.lookup a).isNone then out := out ++ [(a,x)]
  let mut free := ["Alice","Bob","Carol","Dave","Eve"].filter fun x => !stands.any (·.2 == x)
  for a in senders do
    if (out.lookup a).isSome then continue
    out := out ++ [(a,free.headD s!"account {a}")]
    free := free.tail
  -- A field can hold somebody else than the contract with its name, and two contracts can have fields of the same name.
  for (a,x) in fields do
    if (out.lookup a).isSome then continue
    let same := (out.filter fun (_,y) => y == x || y.startsWith s!"another {x}").length
    out := out ++ [(a,if same = 0 then x else if same = 1 then s!"another {x}" else s!"another {x} ({same})")]
  return out

def Story.names (p : Core.Spec) (t : Story) (stands : Names) : Names :=
  let made := t.entries.flatMap (·.children)
  let made := made.zipIdx.map fun ((a,x),i) => (a,if (made.filter (·.2 == x)).length ≤ 1 then s!"the new {x}" else s!"{x} number {((made.take (i+1)).filter (·.2 == x)).length}")
  namesFor ((t.creator.self,p.name) :: made) (t.entries.flatMap (·.senders) ++ [t.creator.sender]).eraseDups (fieldNames p t) stands

/-- Amounts that move in one entry, in their order: asset, from, to, amount. Ether is the asset zero. -/
def Entry.moves (e : Entry) : List (Nat × Nat × Nat × Nat) :=
  let ether (a b v : Nat) := if v = 0 then [] else [(0,a,b,v)]
  let one (self : Nat) (x : Heard) : List (Nat × Nat × Nat × Nat) := match x.request with
    | .send a v _ => ether self a v
    | .create _ _ _ v => match x.reply with | .returned [a] => ether self a v | _ => []
    -- A token that answers `false` has moved nothing.
    | .call a v sig args _ => ether self a v ++ if !x.reply.confirms then [] else match sig.name, args with
      | "transfer", [b,n] => [(a,self,b,n)]
      | "transferFrom", [b,c,n] => [(a,b,c,n)]
      | _, _ => []
  ether e.ctx.sender e.ctx.self e.ctx.value ++ e.calls.zipIdx.flatMap fun (x,i) => one e.ctx.self x ++
    (e.inside[i]?.getD []).flatMap fun d => ether d.ctx.sender d.ctx.self d.ctx.value ++ d.calls.flatMap (one d.ctx.self)

/-- What somebody has of an asset before the call `since + 1`, or before the creation if this is 0, and at the end. At the start
everybody has exactly what all payments take. -/
def Story.wealth (t : Story) (asset who : Nat) (since : Nat := 0) (extra : List (Nat × Funding) := []) : Nat × Nat := Id.run do
  let start : Entry := {ctx := t.creator, input := .plain, store := [], after := []}
  let mut now : Int := 0
  let mut low : Int := 0
  let mut before : Int := 0
  for (e,i) in (start :: t.entries).zipIdx do
    let externalMoves := extra.filterMap fun (k,tx) =>
      if k == i then some (tx.token,tx.sender,tx.recipient,tx.amount) else none
    for (a,b,c,n) in e.moves ++ externalMoves do
      if a ≠ asset then continue
      if b = who then now := now-n
      low := min low now
      if c = who then now := now+n
    if since != 0 && i == since then before := now
  return ((before-low).toNat,(now-low).toNat)

/-- One line of the table of balances: whose, of what, before and after. -/
structure Balance where
  who : String
  what : String
  before : Nat
  after : Nat

def ethers : Names := [(0,"ether")]

def Story.balances (p : Core.Spec) (t : Story) (ns : Names) (since : Nat := 0) (extra : List (Nat × Funding) := []) : List Balance := Id.run do
  let moved := (t.entries.drop since).flatMap (·.moves) |>.map (·.1) |>.eraseDups
  let moved := (moved ++ extra.map (·.2.token)).eraseDups
  let assets := (if since = 0 && t.creator.value ≠ 0 && !moved.contains 0 then [0] else []) ++ moved
  let first := last t.first (t.entries.take since)
  let people := (t.entries.flatMap (·.senders) ++ [t.creator.sender] ++ extra.map (·.2.sender)).eraseDups
  let mut out := []
  for who in (people ++ [t.creator.self] ++ t.entries.flatMap (·.children.map (·.1))).eraseDups do
    for a in assets do
      let (x,y) := t.wealth a who since extra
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
  /-- The contract that is called, if there are several, and how deep inside of a call from outside. -/
  contract : String := ""
  depth : Nat := 0
  made : Bool := false

/-- Four equal calls or more, one after the other, become one row. -/
def Told.joined (xs : List Told) : List Told := Id.run do
  let same (x y : Told) : Bool := x.who == y.who && x.method == y.method && x.args == y.args && x.value == y.value && x.time == y.time && x.answers == y.answers && !x.inner && !y.inner && x.contract == y.contract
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

def Step.told (p : Core.Spec) (ns : Names) (e : Step) (inner : Bool) : Told :=
  let (m,args) : Option Method × List Nat := match e.input with
    | .method s args => (p.methods.find? (Method.canonical · == s),args)
    | _ => (p.receive,[])
  ⟨ns.of e.ctx.sender,(m.map Method.name).getD "a payment",(m.map (named · ns args)).getD [],e.ctx.value,e.ctx.time,(m.map Method.line).getD 0,
    e.values,heard ns e.calls,1,true,inner,"",0,false⟩

def Story.toldBirth (p : Core.Spec) (t : Story) (ns : Names) : Told :=
  ⟨ns.of t.creator.sender,"constructor",named p.creation ns t.args,t.creator.value,t.creator.time,p.creation.line,[],[],1,true,false,"",0,true⟩

def Story.told (p : Core.Spec) (t : Story) (ns : Names) : List Told := Told.joined <|
  t.toldBirth p ns ::
  t.entries.flatMap fun e => e.toStep.told p ns false :: e.inside.flatten.map (·.told p ns true)

structure TransferLine where
  position : Nat
  sender : String
  asset : String
  recipient : String
  quantity : Nat
  forced : Bool := false

def Funding.line (names : Names) (pos : Nat) (tx : Funding) : TransferLine :=
  ⟨pos, names.of tx.sender, (ethers ++ names).of tx.token, names.of tx.recipient, tx.amount, tx.token == 0⟩

def TransferLine.describe (row : TransferLine) : String :=
  let number := toString row.quantity
  let amount := if number.length > 6 && number.startsWith "1" && (number.drop 1).all (· == '0') then
    s!"10^{number.length - 1}" else number
  let when_ := if row.position == 0 then "before the first call" else s!"after call {row.position}"
  if row.forced then
    s!"  {when_}, {row.sender} sends {amount} wei to {row.recipient} without a call"
  else s!"  {when_}, {row.sender} calls {row.asset}.transfer({row.recipient}, {amount})"

/-- A statement that is false, with the history that shows it. -/
structure Counterexample where
  contract : String
  /-- The time of the creation. -/
  time : Nat
  /-- What the statement's own variables stand for. -/
  stands : List (String × String)
  calls : List Told
  balances : List Balance
  transfers : List TransferLine := []
  /-- The balances count from the end of this call, like the claim. -/
  since : Nat := 0
  /-- The contract or the history depends on the block time. -/
  dated : Bool := false
  /-- The part of the statement that is false, and what its two sides are here. -/
  claim : String := ""
  sides : Option (Int × Int) := none
  /-- The same in words, if the claim has a form that is known. -/
  plain : Option String := none
  /-- The line of the source that these calls break, if it is an invariant. -/
  rule : Option Nat := none

/-- Whether a reader has to know the block times. -/
def Story.dated (p : Core.Spec) (t : Story) : Bool := t.entries.any (·.ctx.time != t.creator.time) || usesTime p

/-- A history as data, the way the statement asks for it. -/
inductive Data where
  | story (t : Story)
  /-- Several contracts. `cut` is the earlier moment: so many calls from outside have ended by then. -/
  | saga (t : Saga) (cut : Nat)

def Data.toStory : Data → Story | .story t => t | .saga .. => default
def Data.toSaga : Data → Saga | .saga t _ => t | .story _ => default
def Data.cut : Data → Nat | .saga _ n => n | .story _ => 0

/-- Every call with the state before and after it. -/
def Data.steps : Data → List Step
  | .story t => t.entries.flatMap fun e => e.toStep :: e.inside.flatten
  | .saga t _ => (t.scene.all).map (·.2.2)

/-- The code of the contract has been replaced, see Spec/Host.lean. From then on other code runs. -/
def replaced (s : Store) : Bool := s.state seat [] != 0

/-- Somebody calls a contract whose code has been replaced, and the history goes on as if it had not. No chain shows this. -/
def Data.outlived (d : Data) : Bool := d.steps.any (replaced ·.store)

/-- Who takes part, without the contracts themselves, and how many calls they make. -/
structure Cast where
  people : List Nat
  calls : Nat
  /-- The moments from which something can be counted. Between equal calls, one after the other, there are too many of them. -/
  moments : List Nat

/-- The first moments, all where another kind of call begins, and the end. -/
def Story.moments (t : Story) : List Nat :=
  let n := t.entries.length
  if n ≤ 40 then List.range (n+1) else
  let kinds := t.entries.map fun e => (e.ctx.sender,match e.input with | .method s _ => s | _ => "")
  (((kinds.zip kinds.tail).zipIdx 1).filterMap fun ((a,b),i) => if i ≤ 5 || a != b then some i else none) |> fun out => 0 :: out ++ [n]

def Data.cast : Data → Cast
  -- Whoever creates a contract can own it, so what it holds can be theirs.
  | .story t => ⟨(t.entries.flatMap (·.senders) ++ t.entries.flatMap (·.children.map (·.1))).eraseDups,t.entries.length,t.moments⟩
  | .saga t _ => ⟨t.scene.outer.map (·.ctx.sender) |>.eraseDups,t.scene.length,List.range (t.scene.length+1)⟩

def Data.quote : Data → Lean.Expr
  | .story t => t.quote
  | .saga t _ => toExpr t

/-- Everybody who sends a transaction. -/
def Data.people : Data → List Nat
  | .story t => t.entries.flatMap (·.senders) ++ [t.creator.sender]
  | .saga t _ => t.scene.outer.map (·.ctx.sender) ++ t.births.map (·.creator.sender)

/-- The contracts of a saga with their creations. -/
def Saga.parts (ps : List (String × Core.Spec)) (t : Saga) : List (String × Core.Spec × Story) := ps.zipWith (fun (n,p) b => (n,p,b)) t.births

def Data.names (d : Data) (ps : List (String × Core.Spec)) (stands : Names) : Names := match d with
  | .story t => t.names ((ps.head?.map (·.2)).getD default) stands
  | .saga t _ => namesFor ((t.parts ps).map fun (n,_,b) => (b.creator.self,n)) d.people.eraseDups ((t.parts ps).flatMap fun (_,p,b) => fieldNames p b) stands

def Saga.told (ps : List (String × Core.Spec)) (t : Saga) (ns : Names) : List Told := Told.joined <|
  (t.parts ps).map (fun (n,p,b) => {b.toldBirth p ns with contract := if n == p.name then n else s!"{n} = {p.name}"}) ++ t.scene.all.map fun (depth,k,e) =>
    let (n,p) := ps[k]?.getD default
    -- What one of the contracts answers is told as a call of its own.
    let own := t.births.map fun b => ns.of b.creator.self
    let x := e.told p ns false
    {x with contract := n, method := s!"{n}.{x.method}", depth := depth, answers := x.answers.filter fun (a,_) => !own.contains a}

/-- What everybody has before the call `since + 1` from outside and at the end. Ether that one of the contracts sends with a call
is counted with this call, and not again as something that the other one gets. -/
def Saga.balances (ps : List (String × Core.Spec)) (t : Saga) (ns : Names) (since : Nat) (extra : List (Nat × Funding) := []) : List Balance := Id.run do
  let members := t.births.map (·.creator.self)
  let flat (c : Scene) : List Entry := c.all.map fun (depth,_,e) => {toStep := if depth = 0 then e else {e with ctx := {e.ctx with value := 0}}}
  let some first := t.births.head? | return []
  let births : List Entry := t.births.tail.map fun b => {ctx := b.creator, input := .plain, store := [], after := []}
  let early := births ++ flat (t.scene.take since)
  let money : Story := {first with entries := early ++ flat (t.scene.drop since)}
  let moved := (money.entries.drop early.length).flatMap (·.moves) |>.map (·.1) |>.eraseDups |>.filter (!members.contains ·)
  -- Trades in the public trace count outer calls. The balance trace includes children and births.
  let ledger := extra.map fun (pos,pay) => (births.length + (t.scene.take pos).all.length,pay)
  let moved := (moved ++ extra.map (·.2.token)).eraseDups
  let people := (t.scene.outer.map (·.ctx.sender) ++ t.births.map (·.creator.sender) ++ extra.map (·.2.sender)).eraseDups
  let keep (c : Scene) (k : Nat) (l : Store) : Store := (c.all.filter (·.2.1 = k)).foldl (fun _ x => x.2.2.after) l
  let mut out := []
  for who in people ++ members do
    for a in moved do
      let (x,y) := money.wealth a who (if since = 0 then 0 else early.length) ledger
      if x ≠ 0 || y ≠ 0 then out := out ++ [⟨ns.of who,(ethers ++ ns).of a,x,y⟩]
    for ((n,p,b),k) in (t.parts ps).zipIdx do
      let early := keep (t.scene.take since) k b.first
      let late := keep (t.scene.drop since) k early
      for f in p.tables do
        if f.keys == [.address] && f.value != .address then
          let (x,y) := (early.state f.name [who],late.state f.name [who])
          if x ≠ 0 || y ≠ 0 then out := out ++ [⟨ns.of who,s!"{n}.{f.name}",x,y⟩]
  return out

/-- The history as a report, still without the claim. -/
def Data.report (d : Data) (ps : List (String × Core.Spec)) (ns : Names) (vars : List Lean.Name) (since : Nat := 0)
    (extra : List (Nat × Funding) := []) : Counterexample :=
  let transfers := extra.map fun (pos,tx) => tx.line ns pos
  match d with
  | .story t =>
    let p := (ps.head?.map (·.2)).getD default
    {contract := p.name, time := t.creator.time, stands := [], calls := t.told p ns, transfers, balances := t.balances p ns since extra, since, dated := t.dated p}
  | .saga t cut =>
    let time := ((t.births.head?.map (·.creator.time)).getD 0)
    let stands := match vars with
      | [a,b] => [(a.eraseMacroScopes.toString,if cut = 0 then "right after the creation" else s!"after call {cut}"),(b.eraseMacroScopes.toString,"at the end")]
      | _ => []
    {contract := " and ".intercalate (ps.map (·.2.name)), time, stands, calls := t.told ps ns, transfers, balances := t.balances ps ns (max cut since) extra, since := max cut since,
      dated := t.scene.all.any (·.2.2.ctx.time != time) || ps.any (usesTime ·.2)}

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
  let mut time := x.time
  let mut k := 1
  for c in x.calls do
    let args := ", ".intercalate (c.args.map fun (n,v) => if n.isEmpty then v else s!"{n} = {v}")
    out := out.push <| "  " ++ (if c.made then s!"{c.who} creates {if c.contract.isEmpty then x.contract else c.contract}({args})"
        else if c.depth > 0 then s!"   {"".pushn ' ' (3*(c.depth-1))}{c.who} calls {c.method}({args})" else if c.inner then s!"   while it waits, {c.who} calls {c.method}({args})" else if c.times = 1 then s!"{k}. {c.who} calls {c.method}({args})"
        else s!"{k} to {k+c.times-1}. {c.who} calls {c.method}({args}), {c.times} times") ++
      (if c.value = 0 then "" else s!" with {c.value} wei") ++ (if c.time > time then s!", {c.time - time} seconds later" else "") ++ (if x.dated then s!", at time {c.time}" else "") ++
      (if c.results.isEmpty then "" else if !c.alike then s!" and gets {", ".intercalate (c.results.map toString)} for the last one"
        else s!" and gets {", ".intercalate (c.results.map toString)}" ++ if c.times = 1 then "" else " each time") ++
      (if c.line = 0 then "" else s!"  (line {c.line})")
    for (a,m,vs) in c.answers.eraseDups do out := out.push s!"       {a}.{m} answers {", ".intercalate (vs.map toString)}"
    time := c.time
    unless c.inner || c.made || c.depth > 0 do k := k+c.times
  if !x.transfers.isEmpty then
    for row in x.transfers do out := out.push row.describe
    out := out.push "  Direct transfers affect balances. The specification excludes them from gain."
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
    ("calls",.arr (x.calls.map fun c => .mkObj [("contract",if c.contract.isEmpty then x.contract else c.contract),("caller",c.who),("method",c.method),
      ("args",.arr (c.args.map fun (n,v) => .arr #[.str n,.str v]).toArray),("value",num c.value),("times",num c.times),("inside",.bool (c.inner || c.depth > 0)),("time",num c.time),("line",.num c.line),
      ("results",.arr (c.results.map num).toArray),
      ("answers",.arr (c.answers.map fun (a,m,vs) => .arr #[.str a,.str m,.arr (vs.map num).toArray]).toArray)]).toArray),
    ("transfers", .arr (x.transfers.map fun r => .mkObj [
      ("after",.num r.position), ("from",r.sender), ("token",r.asset),
      ("to",r.recipient), ("amount",num r.quantity)]).toArray),
    ("balances",.arr (x.balances.map fun b => .arr #[.str b.who,.str b.what,num b.before,num b.after]).toArray),("balancesSince",.num x.since),
    ("claim",x.claim),("sides",match x.sides with | some (a,b) => .arr #[.str (toString a),.str (toString b)] | none => .null),
    ("rule",match x.rule with | some n => .num n | none => .null),("broken",x.broken),("replayed",.bool true)]

end Hence.Core.Refute
