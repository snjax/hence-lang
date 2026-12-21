import Hence.IR.Auto.SourceBook
import Hence.DSL.Fixed.Trace
import Hence.DSL.Fixed.Json

namespace TestSourceBook
open HenceSourceBook

def token := include_str "../examples/fixed/Token.hence"
def check (s : String) : Option Model := (parse (s.toUTF8.data.toList.map UInt8.toNat)).toOption
def changed (a b : String) := check (token.replace a b)

#guard (check token).isSome
#guard changed "Account" "Holder" == check token
#guard changed "limit" "credits" == check token
#guard changed "dst.balance = ?" "dst.balance += amount" == check token
#guard changed "src.balance -= amount" "src.balance = ?" == none
#guard changed "creator.balance = initial" "creator.balance = 0" == none
#guard changed "sum(Account.balance) = supply" "sum(Account.balance) = 1" == none
#guard changed "amount)\n    return true" "amount)\n    return false" == none
#guard changed "move(sender, to, amount)" "move(to, sender, amount)" == none
#guard changed "limit(owner, spender) -= amount" "limit(spender, owner) -= amount" == none
#guard changed "2^256 - 1" "2^256 - 2" == none
#guard changed "move(owner, to, amount)" "require amount > 1\n    move(owner, to, amount)" == none
#guard changed "move(owner, to, amount)" "supply = amount\n    move(owner, to, amount)" == none
#guard changed "limit(owner, spender) = amount" "limit(owner, spender) = amount / 0" == none
#guard changed "owner.balance" "Account(msg.sender).balance" == none
#guard (changed "Approval(owner, spender, amount)" "Approval(spender, owner, amount)").isSome
#guard changed "Approval(owner, spender, amount)" "Approval(spender, owner, amount)" != check token
#guard (check (token ++ "\n#eval IO.println 42")).isNone
#guard (check (token ++ "\nimport Lean")).isNone

section
open Hence DSL

private def miniBook : Contract := { name := "Mini", methods := [], invariants := [.sum "units" (.scalar "supply")] }

#guard !determined miniBook [.unknown (.field "other" 0)]
#guard !determined miniBook [.unknown (.field "units" 0), .unknown (.field "units" 1)]
example (src dst n : Nat) (s : DSL.State) :
    OnlySolution ⟨⟨.success 1, []⟩, [.debit (.field "units" src) n, .unknown (.field "units" dst)]⟩ miniBook s := by
  apply oneResult
  rfl

example (src dst n : Nat) (s : DSL.State) :
    OnlySolution ⟨⟨.success 1, []⟩, [.unknown (.field "units" src), .debit (.field "units" src) n,
         .debit (.relation "perms" src dst) n]⟩ miniBook s := by
  apply oneResult
  rfl
end

def typed := ((token.replace "  constructor("
    "  error InsufficientBalance(address, UInt, UInt)\n  error Denied(address, UInt, UInt)\n  constructor(").replace
    "    src.balance -="
    "    require amount <= src.balance else InsufficientBalance(src, src.balance, amount)\n    src.balance -=").replace
    "    move(owner, to, amount)"
    ("    require amount <= limit(owner, spender) else Denied(spender, limit(owner, spender), amount)\n" ++
      "    move(owner, to, amount)")

def typedLate := (((typed.replace
    "    require amount <= src.balance else InsufficientBalance(src, src.balance, amount)\n" "").replace
    "    require amount <= limit(owner, spender) else Denied(spender, limit(owner, spender), amount)\n" "").replace
    "    move(sender, to, amount)"
    "    move(sender, to, amount)\n    require amount <= sender.balance else InsufficientBalance(sender, sender.balance, amount)").replace
    "    move(owner, to, amount)"
    ("    move(owner, to, amount)\n" ++
     "    require amount <= limit(owner, spender) else Denied(spender, limit(owner, spender), amount)\n" ++
     "    require amount <= owner.balance else InsufficientBalance(owner, owner.balance, amount)")

def excluded (s : String) := (check s).map Model.staticExceptions
#guard excluded token == some []
#guard excluded typed == some ["transfer","transferFrom"]
#guard excluded typedLate == some []
#guard (check typedLate).map Model.rows == (check typed).map Model.rows
#guard excluded (typed.replace "external transfer(" "external send(") == some ["send","transferFrom"]
#guard !unconditional ⟨[.boolean false],.write (.scalar "n") .unknown⟩
#guard !knownRead [.address] ⟨[],.check (.arg 1)⟩
#guard !knownRead [.address] ⟨[],.check (.div (.arg 0) (.lit 0))⟩

def reasons (s : String) (i : Nat) :=
  ((check s).bind fun m => m.rows[i]?).map fun row =>
    row.checks.map fun
    | .funds e | .permission e => e.name

#guard reasons typed 3 == some ["InsufficientBalance"]
#guard reasons typed 5 == some ["Denied", "InsufficientBalance"]
#guard (check (typed.replace "Denied(spender," "Denied(owner,")).isNone
#guard (check (typed.replace "amount <= src.balance" "amount < src.balance")).isNone
#guard (check (typed.replace "amount <= limit(owner, spender)" "amount <= limit(spender, owner)")).isNone

def alternate := ((token.replace "external transfer(" "external pay(").replace
  "if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }"
  "limit(owner, spender) -= amount").replace "return true" ""
#guard (check alternate).map (fun m => m.rows.map fun r => (r.name,r.op,r.acknowledge)) ==
  some [("totalSupply", .total, false), ("balanceOf", .balance, false),
        ("allowance", .permission, false), ("pay", .move, false), ("approve", .grant, false),
        ("transferFrom", .delegated false, false)]

def balanceOnly := typed.replace
  "    require amount <= limit(owner, spender) else Denied(spender, limit(owner, spender), amount)\n" ""

def permissionOnly := typed.replace
  "    require amount <= src.balance else InsufficientBalance(src, src.balance, amount)\n" ""

def balanceFirst := permissionOnly.replace
  "    require amount <= limit(owner, spender)"
  ("    require amount <= owner.balance else InsufficientBalance(owner, owner.balance, amount)\n" ++
   "    require amount <= limit(owner, spender)")

#guard reasons balanceOnly 5 == some ["InsufficientBalance"]
#guard reasons permissionOnly 5 == some ["Denied"]
#guard reasons balanceFirst 5 == some ["InsufficientBalance","Denied"]
#guard (check (typed.replace "move(sender, to, amount)"
  "emit Transfer(sender, to, amount)\n    move(sender, to, amount)")).isNone
#guard (check (typed.replace "let spender = Account(msg.sender)"
  "let spender = Account(msg.sender)\n    supply = amount")).isNone

/-- The independent read validator must reject changed slot names, aliases,
    an erased guard, missing methods or a different row under the same ABI. -/
def validates (s : String) : Bool := Id.run do
  let .ok f := Hence.DSL.Source.Factory.parse (s.toUTF8.data.toList.map UInt8.toNat) | return false
  let c := f.program.contract
  let .ok b := lower f | return false
  let a::d::p::_ := c.methods | return false
  let some r := b.rows[0]? | return false
  let check m := checksViews {c with methods := m} b.rows
  return check c.methods &&
    !checksViews c (b.rows.drop 1) &&
    !checksViews c (b.rows.set 0 {r with op := .balance}) &&
    !check (c.methods.set 0 {a with result := .scalar "missing"}) &&
    !check (c.methods.set 1 {d with result := .field "balance" .sender}) &&
    !check (c.methods.set 1 {d with body := [⟨[], .require (.lit 0) none⟩]}) &&
    !check (c.methods.set 2 {p with result := .relation "limit" (.arg 1) (.arg 0)})

#guard validates token
#guard validates typedLate
#guard validates (token.replace "totalSupply" "issued")
#guard validates ((token.replace "supply" "quantity").replace "limit" "grants")

end TestSourceBook

open Hence DSL

namespace TestSourceBook.Replay
abbrev S := HenceSourceBook.State

def maxAddress : Nat := 2^160 - 1
def maxWord : Nat := 2^256 - 1
def addresses := [0, 1, 2, maxAddress]
def values := [0, 1, 2, 3, 4, maxWord, maxWord + 1]

def read (c : Contract) (s : S) : DSL.State
  | .scalar k => if c.scalars.contains k then s.supply else 0
  | .field k a => if c.fields.contains k then s.balances a else 0
  | .relation k a b => if c.relations.contains k then s.limits a b else 0

def keys (c : Contract) : List Key :=
  c.scalars.map Key.scalar ++
  c.fields.flatMap (fun k => addresses.map (Key.field k)) ++
  c.relations.flatMap (fun k => addresses.flatMap (fun x => addresses.map (Key.relation k x)))

/-- For this finite sample the complete support and all valid owners occur
in addresses. A single unknown base has a solution exactly when the upper
and lower checks hold. The existing sum invariant fixes its value. -/
def agreement (c : Contract) (s t : S) (p : Plan) : Bool :=
  let a := read c s
  let b := read c t
  (addresses.map t.balances).sum == t.supply &&
  (keys c ++ p.updates.map Update.target).all fun k =>
    let e := equation k p.updates
    if e.bases == [none] && e.constraints.isEmpty then
      e.minus ≤ a k && e.plus ≤ b k
    else e.known (a k) == some (b k)

def matrix : List Ty → List (List Nat)
  | [] => [[]]
  | t::ts => (if t == .address then addresses ++ [maxAddress + 1] else values).flatMap fun x =>
      (matrix ts).map (x :: ·)

def agree (c : Contract) (s : S) (p : Plan) (words : List Nat)
    (a : Fixed.Answer (Fixed.Result S)) : Bool :=
  match p.result, a with
  | .success _, .success t => t.values == words &&
      p.toOutcome.logs == t.logs.map (fun l => (l.event.name,l.values)) && agreement c s t.state p
  | .failure .empty, .revert none
  | .failure .staticViolation, .staticViolation => true
  | .failure (.typed name xs), .revert (some (.custom e ys _)) => name == e.name && xs == ys
  | _, _ => false

/-- Differential regression, independent of the bytecode proof. Compare
committed effects only. A failed transaction may attempt a log before an
implicit debit check, but it must not publish that log. -/
def replay (text : String) : Except String Nat := do
  let raw := text.toUTF8.data.toList.map UInt8.toNat
  let f ← DSL.Source.Factory.parse raw
  let c := f.program.contract
  let b ← HenceSourceBook.lower f
  unless HenceSourceBook.checksViews c b.rows do throw "uncertified getter"
  let ds := b.rows.map HenceSourceBook.Row.endpoint
  let abi := HenceSourceBook.interfaceOf ds b.events b.errors
  unless abi == some (f.entry.inputs, c.abi) do throw "interface differs"
  let publicABI := Fixed.Interface.mk HenceSourceBook.init.inputs (ds.map (·.header)) b.events
  unless f.abiJson == publicABI.jsonWithErrors b.errors do throw "serialized interface differs"
  unless c.methods.length == b.rows.length do throw "method count differs"
  let mut total := 0
  let mut differing := 0
  for sender in addresses.take 2 do
    let emptyState : S := ⟨0, fun _ => 0, fun _ _ => 0⟩
    for xs in matrix f.entry.inputs ++ [[], [1, 1]] do
      let some p := f.entry.execute {sender, args := xs} | throw "invalid constructor"
      let r := HenceSourceBook.init.init ⟨sender,0,0⟩ xs
      let some answer := (r.bind fun t => .done (Fixed.Result.mk t [] [])).replay []
        | throw "unexpected constructor calls"
      total := total + 1
      unless agree c emptyState p [] answer do throw "constructor differs"
    for allowance in [0,2,maxWord] do
      let s : S := ⟨6,fun a => if a == 0 then 3 else if a == 1 then 2 else if a == 2 then 1 else 0,
        fun a b => if a == 1 && b == sender then allowance else if a == 0 then 2 else 0⟩
      for (m,row) in c.methods.zip b.rows do
        unless m.name == row.endpoint.header.name do throw "method name differs"
        for static in [false,true] do
          for args in matrix m.inputs ++ [[], [1], [1,2,3,4]] do
            let ctx : DSL.Context := {sender, static, args, read := read c s}
            let some source := m.execute ctx | throw "invalid source plan"
            let some p := HenceSourceBook.execute m ctx | throw "invalid Fixed plan"
            if source != p then
              unless static && b.staticExceptions.contains m.name do
                throw s!"{m.name} has an unreported plan difference"
              unless (match source.result with | .failure (.typed ..) => true | _ => false) do
                throw s!"{m.name} has an unexpected static failure"
              differing := differing + 1
            let some answer := row.endpoint.run s ⟨sender,0,0⟩ args false static []
              | throw "unexpected calls"
            let words := match p.result with
              | .success n => if m.output == .unit then [] else [n]
              | _ => []
            total := total + 1
            unless agree c s p words answer do
              throw s!"{m.name} {args}, sender {sender}, allowance {allowance}, static {static}"
  if b.staticExceptions.isEmpty != (differing == 0) then
    throw "expected a concrete static difference in every conditional fixture"
  return total

def sources := [token, typed, typedLate, alternate, balanceOnly, permissionOnly, balanceFirst,
  token.replace "dst.balance = ?" "dst.balance += amount",
  token.replace "src.balance -= amount\n    dst.balance = ?" "dst.balance = ?\n    src.balance -= amount",
  typed.replace "emit Transfer(owner, to, amount)"
    "emit Approval(spender, owner, amount)\n    emit Transfer(owner, to, amount)"]

#eval show IO Unit from do
  let mut count := 0
  for (s, i) in sources.zipIdx do
    match replay s with
    | .ok n => count := count + n
    | .error why => throw (IO.userError s!"source {i} differs at {why}")
  IO.println s!"Checked {count} constructor and method inputs against the parsed rules"

end TestSourceBook.Replay
