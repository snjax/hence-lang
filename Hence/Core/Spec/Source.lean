import Hence.Core.Spec.Resolve
import Hence.Core.Spec.Host
import Hence.Core.Spec.Twice

/-!
The specification of a whole source file. `Spec.parse` is the only entry point
that a certificate needs.
-/
namespace Hence.Core.Spec.Resolve
open Surface (Term Type' Param Source Stmt Head Peer Law Decl Contract)

/-- Declarations of an extended contract come first. -/
def inherited (all : List Contract) : Nat → Contract → M (List (Nat × Decl))
  | 0, _ => throw "circular extends"
  | n+1, c => match c.base with
    | none => pure c.decls
    | some name => do
      let some b := all.find? (·.name == name) | throw s!"unknown contract {name}"
      return (← inherited all n b) ++ c.decls

def inherit (all : List Contract) (c : Contract) : M (List (Nat × Decl)) :=
  return c.shared ++ (← inherited all 16 c)

private def unique (what : String) (xs : List (Nat × String)) : M Unit := do
  let mut seen : List String := []
  for (line,x) in xs do
    if seen.contains x then throw s!"line {line}: {what} {x} is declared twice"
    seen := x :: seen

/-- Everything that an expression can call by name. -/
private def named : Decl → List String
  | .const x _ _ | .curve x .. | .function x _ _ | .transition x _ _ | .endpoint x _ => [x]
  | .enum x members => x :: members
  | .state xs _ => xs
  | .entity x _ fields => x :: fields.map (s!"{x}.{·.name}")
  | .relation x _ _ fields => x :: fields.map (s!"{x}.{·.name}")
  | _ => []

private def trustOf : Option (String × String) → Trust
  | none => .abi
  | some ("assumed",x) => .assumed x (.lit 1)
  | some (_,x) => .certified x

/-- Names of types may be used before their declaration. -/
def types (rows : List (Nat × Decl)) : M Globals := do
  let mut g : Globals := {abi := rows.flatMap fun | (_,.abi xs _) => xs | _ => []}
  for (line,d) in rows do
    if let .enum name xs := d then
      if xs.isEmpty then throw s!"line {line}: {name} is empty"
      g := {g with
        enums := (name,xs) :: g.enums
        consts := xs.zipIdx.map (fun (x,k) => (x,value (.index name) (.lit k))) ++ g.consts}
  let address : Resolved := ⟨⟨.address,none⟩,.address,.address⟩
  -- Interfaces can mention each other, so their names come before their methods.
  for (line,d) in rows do
    match d with
    | .endpoint name _ => g := {g with types := (name,⟨address,false,none⟩) :: g.types}
    | .entity name key _ =>
      let some t := key.type | throw s!"line {line}: the key of an entity needs a type"
      let key ← locate line ({g with types := []}.resolve t)
      g := {g with types := (name,⟨key,true,none⟩) :: g.types}
    | _ => pure ()
  let wide := rows.any fun | (_,.decodes _ _ _ answers) => answers | _ => false
  let mut interfaces : List (String × List PeerMethod) := []
  for (line,d) in rows do
    if let .interface name heads := d then
      let ms ← locate line do heads.mapM fun h => do
        let (inputs,ins) ← g.signature h.params
        let (outputs,outs) ← g.signature ((h.outputs.getD []).map fun t => {type := some t})
        let (inputs,outputs) ← g.travels true s!"{name}.{h.name}" inputs outputs
        let said := ((g.outside false s!"{name}.{h.name}" h.params.length).bind (·.said)).getD h.name
        return {name := h.name, sig := ⟨said,inputs,outputs,h.view,h.payable,wide⟩, inputs := ins, outputs := outs}
      interfaces := (name,ms) :: interfaces
  let link (p : Peer) : M (List PeerMethod × Trust) := do
    let some ms := interfaces.lookup p.interface | throw s!"unknown interface {p.interface}"
    -- The answers of a certified contract have their types.
    let trust := trustOf p.trust
    return (if trust matches .certified _ then ms.map fun m => {m with sig := {m.sig with wide := false}} else ms,trust)
  let mut linked := []
  for (line,d) in rows do
    match d with
    | .endpoint name p => linked := (name,← locate line (link p)) :: linked
    | _ => pure ()
  return {g with interfaces, types := g.types.map fun (name,t) => (name,{t with peer := linked.lookup name})}

structure Built where
  g : Globals
  tables : List Table := []
  events : List Event := []
  errors : List ErrorDecl := []

private def Built.table (b : Built) (name group : String) (keys : List Resolved) (r : Resolved) : M Built := do
  let last ← r.set.mapM fun set => return Ty.index (← b.g.size set)
  let row : Table := ⟨name,group,keys.map (·.word) ++ last.toList,r.ty⟩
  let info : TableInfo := ⟨r.toShape,keys.map (·.kind)⟩
  return {b with tables := b.tables ++ [row], g := {b.g with tables := (name,info) :: b.g.tables}}

private def Built.fields (b : Built) (group : String) (keys : List Resolved) (ps : List Param) : M Built :=
  ps.foldlM (init := b) fun b p => do
    let some t := p.type | throw s!"{p.name} has no type"
    b.table s!"{group}.{p.name}" group keys (← b.g.resolve t)

/-- References to a local curve variable, including in list indices and call arguments. -/
private partial def usesLocal (name : String) : Term → Bool
  | .name x => x == name
  | .num _ | .hex .. | .address _ | .text _ => false
  | .not t | .field t _ => usesLocal name t
  | .at x y | .bin _ x y => usesLocal name x || usesLocal name y
  | .ite c x y => usesLocal name c || usesLocal name x || usesLocal name y
  | .app _ xs | .tuple xs | .vector xs => xs.any (usesLocal name)
  | .invoke t _ xs => usesLocal name t || xs.any (usesLocal name)
  | .over _ x _ body => x != name && usesLocal name body

def declare (b : Built) : Decl → M Built
  | .const x set t => do
    if (b.g.consts.lookup x).isSome then throw s!"{x} is declared twice"
    let v ← b.g.expr {} t
    let v ← match set with
      | some s => b.g.cast ⟨v.kind,some s⟩ v
      | none => pure v
    unless v.exprs.all (fun | .lit _ => true | _ => false) do throw s!"{x} is not constant"
    return {b with g := {b.g with consts := (x,v) :: b.g.consts}}
  | .state xs t => do
    let r ← b.g.resolve t
    xs.foldlM (fun b x => b.table x x [] r) b
  | .entity name key fields => do
    let some t := key.type | throw "the key of an entity needs a type"
    let r ← b.g.keyed t
    b.fields name [{r with kind := .named name}] fields
  | .relation name keys result fields => do
    let ks ← keys.mapM b.g.keyed
    match result with
    | some t => b.table name name ks (← b.g.resolve t)
    | none => b.fields name ks fields
  | .curve name ps d lets eq => do
    b.g.checkNames (ps ++ (d :: lets.map (·.1)).map ({name := ·}))
    unless eq matches .bin ">=" _ _ | .bin "<=" _ _ do throw (notCurve name)
    let mut uses := [eq]
    for (x, rhs) in lets.reverse do
      unless uses.any (usesLocal x) do throw s!"{name} does not use {x}, so leave this let out"
      uses := rhs :: uses
    return {b with g := {b.g with curves := (name,ps,d,lets,eq) :: b.g.curves}}
  | .function name ps t => do
    b.g.checkNames ps
    return {b with g := {b.g with functions := (name,ps,t) :: b.g.functions}}
  | .event name ps => do
    let (slots,shapes) ← b.g.signature ps
    let asked := b.g.outside true name slots.length
    let slots ← match asked with
      | some x => locate x.line (travels false (x.inputs.map (·.2)) slots)
      | none => pure slots
    -- Without a line in the `abi` section, the first three addresses are indexed.
    let usual := slots.zipIdx.map fun (s,k) =>
      s.abi == "address" && ((slots.take k).filter (·.abi == "address")).length < 3
    let marks := asked.elim usual (·.inputs.map (·.1))
    if (marks.filter id).length > 3 then throw "at most three indexed values"
    if (slots.zip marks).any (fun (s,i) => i && (s.count.isSome || s.wire == .string)) then
      throw "an indexed value has to fit one word"
    let rows := slots.zip marks
    return {b with events := b.events ++ [⟨name,rows⟩], g := {b.g with events := (name,shapes) :: b.g.events}}
  | .error name ps => do
    let (slots,shapes) ← b.g.signature ps
    return {b with errors := b.errors ++ [⟨name,slots⟩], g := {b.g with errors := (name,shapes) :: b.g.errors}}
  | _ => pure b

private def foreign : Nat → Expr → Option String
  | 0, _ => some "an expression that is nested too deeply"
  | n+1, e => match e with
    | .lit _ | .var _ => none
    | .ctx .sender => some "caller"
    | .ctx .value => some "paid"
    | .ctx .time => some "now"
    | .ctx .self => some "self"
    | .ctx .balance => some "self.balance"
    | .read _ ks => ks.findSome? (foreign n)
    | .op _ x y => foreign n x <|> foreign n y
    | .ite c x y => foreign n c <|> foreign n x <|> foreign n y

/-- `what` has to be determined by the fields of the contract. -/
private def stateOnly (what : String) (e : Expr) : M Expr := do
  if let some x := foreign fuel e then
    throw s!"{what} depends only on the fields of the contract, and {x} is not one of them"
  return e

/-- `each k in S { p }` is one rule for every member of `S`. -/
private def rules {α} (rule : Scope → Term → M α) (g : Globals) (sc : Scope) : Nat → Term → M (List α)
  | n+1, .over "each" k set p => do
    let rows ← (List.range (← g.size set)).mapM fun i => do
      rules rule g (← sc.bind g k (value (.index set) (.lit i))) n p
    return rows.flatten
  | _, t => do return [← rule sc t]

private def conditions (g : Globals) (sc : Scope) : Nat → Term → M (List Expr) :=
  rules (fun sc t => do (← g.expr sc t).bool) g sc

/- ## Sums over records -/

/-- What is added up: the types of the keys with their names, and the summand with a variable for each of them. -/
private structure Summed where
  keys : List (String × Ty) := []
  part : Expr

/-- Both forms of a sum over records: a whole table, or `sum x in T { … }`, also one inside of another. -/
private def summed (b : Built) (sc : Scope) : Nat → Term → M (Option Summed)
  | n+1, .over "sum" x type t => do
    unless b.g.many type do return none
    let key ← b.g.resolve ⟨type,none⟩
    if (b.g.types.lookup type).any (!·.isEntity) then throw s!"{type} is not an entity"
    let sc := {← sc.bind b.g x (value key.kind (.var sc.depth)) with depth := sc.depth+1}
    let {keys,part} ← match ← summed b sc n t with
      | some s => pure s
      | none => pure {part := ← (← b.g.expr sc t).nat}
    return some {keys := (x,key.word) :: keys, part}
  | _, .app "sum" [t] => do
    let name := match t with
      | .name x => x
      | .field (.name e) f => s!"{e}.{f}"
      | _ => ""
    let some row := b.tables.find? (·.name == name) | throw "expected a table or Entity.field inside sum"
    unless row.value == .uint || (row.value matches .word _) do throw "only numbers have a sum"
    return some {keys := row.keys.map (name,·), part := .read name ((List.range row.keys.length).map fun i => .var (sc.depth+i))}
  | _, _ => return none

/-- What an expression is for a record that nobody has written to: a number, something that depends on keys or other
fields, or without a value, as a quotient by zero. -/
private inductive Blank where
  | is (n : Nat)
  | open_
  | undefined
  deriving BEq

/-- All fields at a key from `free` on are zero there. `key` stands for every key. A product with zero counts as zero also
if the other factor is open. That it has a value is asked with `.is 0` for the keys, where `10 / k` has none. -/
private def blank (free : Nat) (key : Blank) : Nat → Expr → Blank
  | 0, _ => .open_
  | n+1, e => match e with
    | .lit k => .is k
    | .var _ => key
    | .ctx _ => .open_
    | .read _ ks => if ks.any fun | .var i => free ≤ i | _ => false then .is 0 else .open_
    | .op o x y => match o, blank free key n x, blank free key n y with
      | _, .undefined, _ | _, _, .undefined => .undefined
      | .mul, .is 0, _ | .mul, _, .is 0 => .is 0
      | o, .is x, .is y => (o.apply x y).elim .undefined .is
      | .div, _, .is 0 | .mod, _, .is 0 => .undefined
      | _, _, _ => .open_
    | .ite c x y => match blank free key n c, blank free key n x, blank free key n y with
      | .undefined, _, _ => .undefined
      | .is 0, _, y => y
      | .is _, x, _ => x
      | .open_, x, y => if x == y then x else .open_

/-- Every field in a summand has the keys of the sum among its own. Another one would change all summands at once. -/
private def local_ (b : Built) (free : Nat) (keys : List (String × Ty)) : Nat → Expr → M Unit
  | 0, _ => throw Surface.tooLong
  | n+1, e => match e with
    | .lit _ | .var _ | .ctx _ => pure ()
    | .op _ x y => do local_ b free keys n x; local_ b free keys n y
    | .ite c x y => do local_ b free keys n c; local_ b free keys n x; local_ b free keys n y
    | .read t ks => do
      let some row := b.tables.find? (·.name == t) | pure ()
      unless ks.all fun k => k matches .var _ || k.scoped free do
        throw s!"{t} is read at a key that is computed from {String.intercalate ", " (keys.map (·.1))}. Inside of a sum the key is the name itself"
      for ((x,ty),i) in keys.zipIdx do
        unless ks.contains (.var (free+i)) do
          throw s!"{t} is the same for every {x}, so it does not belong into the sum. Write it on the other side of =="
        unless (ks.zip row.keys).all fun (k,ty') => k != .var (free+i) || ty' == ty do
          throw s!"{t} has keys of another type than {x}"

/-- The summand of a sum, if it makes sense: a record that nobody has written to does not count. -/
private def summand (b : Built) (sc : Scope) (s : Summed) : M Expr := do
  local_ b sc.depth s.keys fuel s.part
  let x := (s.keys.head?.map (·.1)).getD ""
  match blank sc.depth .open_ fuel s.part, blank sc.depth (.is 0) fuel s.part with
  | .undefined, _ => throw s!"for a {x} that nobody has written to this has no value, because it divides by zero or subtracts too much"
  | _, .undefined => throw "with 0 for every key this has no value, because it divides by zero or subtracts too much"
  | .is 0, _ => pure ()
  | _, _ => throw s!"every {x} that nobody has written to would count in this sum. Multiply by one of its fields, or count only \
      where one of them is not zero"
  stateOnly "an invariant" s.part

/-- One rule of an invariant, behind the keys of `outer`. -/
private def ruled (b : Built) (outer : List Ty) (sc : Scope) (t : Term) : M Spec.Rule := do
  let closed := stateOnly "an invariant"
  let sides ← match t with
    | .bin "==" x y => do
      match ← summed b sc fuel x, ← summed b sc fuel y with
      | some s, none => pure (some (s,y))
      | none, some s => pure (some (s,x))
      | some _, some _ => throw oneSum
      | none, none => pure none
    | _ => pure none
  if let some (s,total) := sides then
    return .sum outer (s.keys.map (·.2)) (← summand b sc s) (← closed (← (← b.g.expr sc total).nat))
  let test ← closed (← (← b.g.expr sc t).bool)
  return if outer.isEmpty then .holds test else .every outer test

/- ## Ether -/

/-- Whether a term speaks about the contract's ether, also in a function that it calls. -/
private def aboutEther (g : Globals) : Nat → Term → Bool
  | 0, _ => false
  | n+1, t => match t with
    | .field (.name "self") "balance" => true
    | .app f xs => xs.any (aboutEther g n) || (g.functions.lookup f).any fun (_,body) => aboutEther g n body
    | .bin _ x y | .at x y => aboutEther g n x || aboutEther g n y
    | .ite c x y => aboutEther g n c || aboutEther g n x || aboutEther g n y
    | .vector xs | .tuple xs | .invoke _ _ xs => xs.any (aboutEther g n)
    | .not x | .field x _ | .over _ _ _ x => aboutEther g n x
    | .num _ | .address _ | .text _ | .hex .. | .name _ => false

private def _root_.Hence.Core.Spec.Surface.Law.aboutEther (g : Globals) : Law → Bool
  | .holds t | .every _ t => Resolve.aboutEther g fuel t
  | .grows x y => Resolve.aboutEther g fuel x || Resolve.aboutEther g fuel y

/-- The amount `E` of a line `E <= self.balance`. An invariant that does not speak about ether has none. -/
private def due (b : Built) (law : Law) : M (Option Due) := do
  unless law.aboutEther b.g do return none
  let form := "an invariant about the ether of a contract has the form amount <= self.balance. Anybody can send ether to it without \
    a call, so it can always have more"
  let whole := "the ether has to cover what the contract owes to all of them together, so this line has no each. Write the sum, \
    as in sum(Member.deposit) <= self.balance"
  match law with
  | .every .. | .holds (.over "each" ..) => throw whole
  | .grows .. => throw form
  | .holds t =>
    let (amount,ether) ← match t with
      | .bin "<=" x y | .bin ">=" y x => pure (x,y)
      | _ => throw form
    unless !aboutEther b.g fuel amount && ether matches .field (.name "self") "balance" do throw form
    if let some s ← summed b {} fuel amount then return some (.sum (s.keys.map (·.2)) (← summand b {} s))
    return some (.value (← stateOnly "the amount that self.balance covers" (← (← b.g.expr {} amount).nat)))

/- ## Assumptions -/

/-- Replaces the calls of `f(x, y)` in a condition by the name of the answer. All of them have to be the same. -/
private def asks (methods : List String) (seen : Option (String × List String)) :
    Nat → Term → M (Term × Option (String × List String))
  | 0, _ => throw Surface.tooLong
  | n+1, t => do
    let two (make : Term → Term → Term) (a b : Term) := do
      let (a,seen) ← asks methods seen n a
      let (b,seen) ← asks methods seen n b
      return (make a b,seen)
    match t with
    | .app f args =>
      if !methods.contains f then
        let (args,seen) ← args.foldlM (init := ([],seen)) fun (done,seen) a => do
          let (a,seen) ← asks methods seen n a
          return (done ++ [a],seen)
        return (.app f args,seen)
      let names ← args.mapM fun | .name x => pure x | _ => throw s!"write names for the arguments of {f}"
      if seen.any (· != (f,names)) then throw "one condition of an assumption speaks about one answer"
      return (.name "the answer",some (f,names))
    | .field t x => do let (t,seen) ← asks methods seen n t; return (.field t x,seen)
    | .not t => do let (t,seen) ← asks methods seen n t; return (.not t,seen)
    | .over how x set t => do let (t,seen) ← asks methods seen n t; return (.over how x set t,seen)
    | .at a b => two .at a b
    | .bin op a b => two (.bin op) a b
    | .ite c a b => do
      let (c,seen) ← asks methods seen n c
      let (a,seen) ← asks methods seen n a
      let (b,seen) ← asks methods seen n b
      return (.ite c a b,seen)
    | t => return (t,seen)

/-- The laws of an assumption for each method that it mentions. -/
private def laws (g : Globals) (name interface : String) (ts : List Term) : M (List (PeerMethod × Expr)) := do
  let some methods := g.interfaces.lookup interface | throw s!"unknown interface {interface}"
  let rows ← ts.flatMapM fun t => do
    let (t,some (f,names)) ← asks (methods.map (·.name)) none fuel t
      | throw s!"a condition of an assumption speaks about an answer of {interface}"
    let some m := methods.find? fun m => m.name == f && m.inputs.length == names.length
      | throw s!"{interface} has no method {f} with {names.length} arguments"
    let [_] := m.outputs | throw s!"{f} does not return one value"
    let (vs,sc) ← g.fresh {} (m.inputs ++ m.outputs)
    let mut scope := sc
    for (x,v) in (names ++ ["the answer"]).zip vs do scope ← scope.bind g x v
    let es ← conditions g scope fuel t
    unless es.all (·.about sc.depth) do throw "an assumption speaks only about the arguments and the answer of one call"
    return es.map (m,·)
  let mut out : List (PeerMethod × Expr) := []
  for (m,e) in rows do
    out := match out.find? (·.1.sig == m.sig) with
      | none => out ++ [(m,e)]
      | some _ => out.map fun (m',e') => (m',if m'.sig == m.sig then .and e' e else e')
  for (m,law) in out do
    if let .error args := example? m.sig law then
      throw s!"no answer of {m.name}({String.intercalate ", " (args.map toString)}) was found that obeys {name}"
  return out

/-- Attach the laws to the endpoints that assume them. -/
def assume (rows : List (Nat × Decl)) (g : Globals) : M Globals := do
  let known ← rows.filterMapM fun
    | (line,.assumption name i ts) => locate line do return some (name,i,← laws g name i ts)
    | _ => pure none
  let mut g := g
  for (line,d) in rows do
    let (type,p) ← match d with
      | .endpoint type p => pure (type,p)
      | _ => continue
    let some ("assumed",name) := p.trust | continue
    let some (_,_,laws) := known.find? fun (x,i,_) => x == name && i == p.interface
      | throw s!"line {line}: there is no assumption {name} of {p.interface}"
    let give (m : PeerMethod) := {m with law := (laws.find? (·.1.sig == m.sig)).elim (.lit 1) (·.2)}
    g := {g with types := g.types.map fun (x,t) =>
      (x,if x == type then {t with peer := t.peer.map fun (ms,trust) => (ms.map give,trust)} else t)}
  return g

/-- Whether a division appears in a term or in a function that it calls. It would round. -/
private def divides (g : Globals) : Nat → Term → Bool
  | 0, _ => true
  | n+1, t => match t with
    | .bin op x y => op == "/" || divides g n x || divides g n y
    | .app f xs => xs.any (divides g n) || (g.functions.lookup f).any fun (_,body) => divides g n body
    | .ite c x y => divides g n c || divides g n x || divides g n y
    | .at x y => divides g n x || divides g n y
    | .vector xs | .tuple xs | .invoke _ _ xs => xs.any (divides g n)
    | .not x | .field x _ | .over _ _ _ x => divides g n x
    | .num _ | .hex .. | .address _ | .text _ | .name _ => false

/-- The tables that an expression reads, with their keys. -/
private def entries : Nat → Expr → List (String × List Expr)
  | n+1, .read t ks => (t,ks) :: ks.flatMap (entries n)
  | n+1, .op _ x y => entries n x ++ entries n y
  | n+1, .ite c x y => entries n c ++ entries n x ++ entries n y
  | _, _ => []

/-- A rule for each `a: A, b: B` is about the entries of a table with exactly these keys. A rule about two records of
different tables would have to be used for every pair of them. -/
private def entire (b : Built) (names : List String) (keys : List Ty) (e : Expr) : M Unit := do
  let vars := (List.range keys.length).map Expr.var
  let rows := entries fuel e
  if keys.length < 2 || rows.any fun (t,ks) => ks == vars && b.tables.any fun row => row.name == t && row.keys == keys then return
  if let some (t,_) := rows.find? fun (_,ks) => ks.length == vars.length && vars.all ks.contains then
    throw s!"the names behind each stand in another order, or with other types, than the keys of {t}"
  throw s!"a rule about two records cannot be written yet, only one about the entries of a table with the keys {String.intercalate ", " names}. \
    A field between the records can help, as in each a: A, a.x <= most and each b: B, most <= b.y"

def invariant (b : Built) : Law → M (List Spec.Rule) := fun law => do
  let closed := stateOnly "an invariant"
  match law with
  | .holds t => rules (ruled b []) b.g {} fuel t
  | .every names t => do
    let mut sc : Scope := {}
    let mut keys := []
    for (x,type) in names do
      unless b.g.many type do throw s!"{type} is an enum, write `each {x} in {type} \{ … }`"
      if b.tables.any (·.group == type) && (b.g.types.lookup type).isNone then
        throw s!"{type} is a relation. Name its keys instead, as in each a: address, b: address, {type}(a, b) <= 100"
      if (b.g.types.lookup type).any (!·.isEntity) then throw s!"{type} is not an entity"
      let key ← b.g.resolve ⟨type,none⟩
      sc := {← sc.bind b.g x (value key.kind (.var sc.depth)) with depth := sc.depth+1}
      keys := keys ++ [key.word]
    let rows ← rules (ruled b keys) b.g sc fuel t
    for row in rows do
      match row with
      | .every _ e | .sum _ _ _ e => entire b (names.map (·.1)) keys e
      | _ => pure ()
    return rows
  | .grows x y => do
    if divides b.g fuel x || divides b.g fuel y then
      throw "nondecreasing compares one exact fraction, but a division inside of it rounds. Write a * c / b for a / b * c, and a / (b * c) for a / b / c"
    return [.grows (← closed (← (← b.g.expr {} x).nat)) (← closed (← (← b.g.expr {} y).nat))]

private def slotOf (g : Globals) (s : Shape) : M Slot := do
  let (ty,wire) ← match s.kind with
    | .nat => pure (Ty.uint,Wire.uint 256)
    | .bool => pure (.bool,.bool)
    | .address => pure (.address,.address)
    | .bytes32 => pure (.bytes32,.bytes32)
    | .text m => pure (.text m,.string)
    | .index set => pure (.index (← g.size set),.uint 256)
    | .named x => match g.types.lookup x with
      | some n => pure (n.key.ty,n.key.wire)
      | none => throw s!"unknown type {x}"
  return ⟨"",ty,wire,← s.set.mapM g.size⟩

/-- A type that names this kind. -/
private def Kind.type : Kind → Type'
  | .nat => ⟨"UInt",none⟩
  | .bool => ⟨"bool",none⟩
  | .address => ⟨"address",none⟩
  | .bytes32 => ⟨"bytes32",none⟩
  | .text n => ⟨"String",some (toString n)⟩
  | .index x | .named x => ⟨x,none⟩

/-- `view x = t` in the `abi` section. If `t` is a whole table, its keys become parameters. -/
private def reader (g : Globals) (line : Nat) (name : String) (t : Term) : M (Head × List Stmt) := do
  let (table,entry) := match t with
    | .name x => (x,fun | [] => t | ks => .app x ks)
    | .field (.name e) f => (s!"{e}.{f}",fun
      | [k] => if (g.types.lookup e).isSome then .field k f else .field (.app e [k]) f
      | ks => .field (.app e ks) f)
    | t => ("",fun _ => t)
  let info := (g.tables.lookup table).getD {toShape := ⟨.nat,none⟩, keys := []}
  if let some n := info.set.bind Surface.number then
    throw s!"{table} is a list of {n} values. Name one, such as {table}[0], or use an enum in place of the length"
  let params := (info.keys ++ (info.set.map Kind.index).toList).zipIdx.map fun (k,i) =>
    ({name := s!"_{i+1}", type := some (Kind.type k)} : Param)
  let names := params.map (Term.name ·.name)
  let one := entry (names.take info.keys.length)
  let one := if info.set.isSome then names.getLast?.elim one (.at one) else one
  return ({name, params, view := true},[.ret line (.term one)])

inductive Role where
  | external | creation | internal
  deriving BEq

def method (g : Globals) (defs : List Transition) (role : Role) (line : Nat) (h : Head)
    (domain : Option Term) (body : List Stmt) : M Method := locate line do
  let (inputs,shapes) ← g.signature h.params
  -- A written text can travel as `bytes32`.
  let asked := if role == .external then g.outside false h.name h.params.length else none
  let words := asked.any (·.outputs == some ["bytes32"])
  let body := if words then body.map fun
      | .ret line (.term (.text s)) => .ret line (.term (.app "bytes32" [.text s]))
      | s => s
    else body
  if role == .external then
    for s in shapes do
      if let .named x := s.kind then
        if (g.types.lookup x).any fun t => t.peer.any (·.2 != .abi) then
          throw s!"a caller cannot supply a certified {x}"
  let (vs,sc) ← g.fresh {} shapes
  let mut scope := sc
  for (p,v) in h.params.zip vs do scope ← scope.bind g p.name v
  let body := (domain.map fun t => Stmt.require line (.term t) none).toList ++ body
  let unpaid := if role == .internal || h.payable then none else some h.name
  let (code,out,_) ← block {g := {g with unpaid}, view := h.view} defs scope fuel body
  if out.isSome && code.falls then throw s!"{h.name} does not return a value on every path"
  if let some c := Twice.find scope.depth code then throw (c.print h.name)
  if let some why := Twice.idle scope.depth code then throw why
  let shapes := out.getD []
  let outputs ← match h.outputs with
    | none => shapes.mapM (slotOf g)
    | some ts => do
      let rs ← ts.mapM g.resolve
      unless rs.length == shapes.length && (rs.zip shapes).all (fun (r,s) => r.set == s.set && g.fits r.kind s.kind) do
        throw "the returned values do not match the declared types"
      rs.mapM (g.slot "")
  if role == .creation && !outputs.isEmpty then throw "a constructor returns nothing"
  let (inputs,outputs) ← if role == .internal then pure (inputs,outputs) else g.travels false h.name inputs outputs
  -- A method without any effect is a view, also without the word.
  let view := h.view || role == .external && !h.payable && code.quiet
  return {name := h.name, abi := asked.bind (·.said), inputs, outputs, view, payable := h.payable, body := code, line}

/-- Constructors of the contracts before this one, for `create`. The code of a contract contains the code of those that it
    creates, so there can be no circle. -/
private def creations (all : List Contract) (self : String) :
    M (List (String × List Slot × List Shape × Bool)) :=
  (all.takeWhile (·.name != self)).mapM fun c => do
    let rows ← inherit all c
    let head := (rows.findSome? fun | (_,.creation h _) => some h | _ => none).getD {name := "constructor"}
    let g ← types rows
    let (slots,shapes) ← g.signature head.params
    let (slots,_) ← g.travels false "constructor" slots []
    let plain := shapes.map fun s => match s.kind with
      | .named _ => {s with kind := .address}
      | .index _ => {s with kind := .nat}
      | _ => s
    return (c.name,slots,plain,head.payable)

/-- Everything that a contract declares, with its state and constants in scope. -/
private def built (all : List Contract) (c : Contract) : M (List (Nat × Decl) × Built) := do
  let rows ← inherit all c
  let names := rows.flatMap fun (l,d) => (named d).map (l,·)
  unique "name" names
  if let some (l,x) := names.find? (["sum","nondecreasing"].contains ·.2) then
    throw s!"line {l}: {x} has its own meaning in an invariant, choose another name"
  unique "event" (rows.filterMap fun | (l,.event x _) => some (l,x) | _ => none)
  unique "error" (rows.filterMap fun | (l,.error x _) => some (l,x) | _ => none)
  unique "interface" (rows.filterMap fun | (l,.interface x _) => some (l,x) | _ => none)
  unique "assumption" (rows.filterMap fun | (l,.assumption x ..) => some (l,x) | _ => none)
  let entries := rows.flatMap fun
    | (_,.method h _ _) => [h.name]
    | (_,.abi _ views) => views.map (·.2.1)
    | _ => []
  let ether := if rows.any (·.2 matches .receive ..) then ["receive"] else []
  let mut b : Built := {g := {← types rows with creations := ← creations all c.name, entries := entries.eraseDups ++ ether}}
  for (l,x) in names do locate l (usable x)
  -- Constants and state are visible in every definition, wherever they are declared.
  for (line,d) in rows do b ← locate line (declare b d)
  return (rows,{b with g := ← assume rows b.g})

def contract (all : List Contract) (c : Contract) : M Spec := do
  let (rows,b) ← built all c
  let mut invariants := []
  let mut owes := none
  for (line,d) in rows do
    let .invariant law := d | continue
    match ← locate line (due b law) with
    | none => invariants := invariants ++ (← locate line (invariant b law)).map (⟨line,·⟩)
    | some due =>
      if owes.isSome then throw s!"line {line}: a second invariant about self.balance. Both could hold while the ether covers only one \
        of them. Write one line with everything that the contract owes, as in held + fees <= self.balance"
      owes := some ⟨line,due⟩
  let mut defs : List Transition := []
  let mut methods := []
  let mut creation : Method := {name := "constructor", body := .stop}
  let mut receive := none
  let mut decoding : Spec.Decoding := {}
  let mut any := false
  for (line,d) in rows do
    match d with
    | .decodes short created wide answers =>
      if decoding != {} then throw s!"line {line}: second line about decoding"
      decoding := {short,created,wide,answers}
    | .transition name ps body =>
      locate line (b.g.checkNames ps)
      -- Check it even if nobody uses it.
      let _ ← method b.g defs .internal line {name, params := ps} none body
      defs := ⟨name,ps,body⟩ :: defs
    | .creation h body =>
      unless creation.line == 0 do throw s!"line {line}: second constructor"
      creation ← method b.g defs .creation line h none body
    | .method h domain body => methods := methods ++ [← method b.g defs .external line h domain body]
    | .abi _ views => for (line,name,t) in views do
        let (h,body) ← locate line (reader b.g line name t)
        methods := methods ++ [← method b.g defs .external line h none body]
    | .receive every body =>
      any := every
      if receive.isSome then throw s!"line {line}: second receive"
      receive := some {← method b.g defs .external line {name := "receive", payable := true} none body with outputs := []}
    | _ => pure ()
  unique "method" (methods.map fun m => (m.line,m.canonical))
  -- The report and the gas bounds call ether without calldata `receive()`.
  if let some m := methods.find? (·.canonical == "receive()") then
    let line := ((b.g.abi.find? fun x => x.said == some "receive" && x.inputs.isEmpty).map (·.line)).getD m.line
    throw s!"line {line}: receive() is the name for ether without calldata, so this method needs another name"
  -- Every line of the `abi` section belongs to a declaration.
  let key (event : Bool) (name : String) (count : Nat) := (if event then "event " else "") ++ s!"{name} with {count} values"
  let known := (creation :: methods).map (fun m => key false m.name m.inputs.length) ++
    b.events.map (fun e => key true e.name e.inputs.length) ++
    rows.flatMap fun | (_,.interface x hs) => hs.map (fun h => key false s!"{x}.{h.name}" h.params.length) | _ => []
  let replacing := b.g.abi.filter (·.upgrade)
  unique "method" (replacing.map fun x => (x.line,"upgrade"))
  for x in replacing do
    unless rows.any (·.2 matches .upgradeable _) do throw s!"line {x.line}: nothing says who may upgrade {c.name}"
    unless !x.event && x.inputs.map (·.2) == ["address"] && x.outputs.all (·.isEmpty) do
      throw s!"line {x.line}: the method that upgrades takes one address and returns nothing"
  let lines := (b.g.abi.filter (!·.upgrade)).map fun x => (x.line,key x.event x.name x.inputs.length)
  unique "abi line" lines
  for (line,x) in lines do
    unless known.contains x do throw s!"line {line}: there is no {x}"
  return ⟨c.name,b.tables,invariants,b.events,b.errors,creation,methods,receive,decoding,any,owes⟩

/- ## Upgrades -/

/-- In a line of an upgrade `old.x` is one name. -/
private def oldNames : Nat → Term → Term
  | 0, t => t
  | n+1, t =>
    let go := oldNames n
    match t with
    | .field (.name "old") x => .name s!"old.{x}"
    | .field t x => .field (go t) x
    | .at t i => .at (go t) (go i)
    | .app f xs => .app f (xs.map go)
    | .bin o x y => .bin o (go x) (go y)
    | .not x => .not (go x)
    | .ite c x y => .ite (go c) (go x) (go y)
    | .over how x set t => .over how x set (go t)
    | t => t

/-- Reads of `old.x` become reads of `x` in the old state. -/
private def aged : Nat → Expr → Expr
  | 0, e => e
  | n+1, e => match e with
    | .read t ks => .read (t.dropPrefix "old.").toString (ks.map (aged n))
    | .op o x y => .op o (aged n x) (aged n y)
    | .ite c x y => .ite (aged n c) (aged n x) (aged n y)
    | e => e

/-- `x`, or `E.x` for a field of an entity or a relation. -/
private def fieldName : Term → Option String
  | .name x => some x
  | .field (.name e) x => some s!"{e}.{x}"
  | _ => none

/-- Who may replace the code. -/
private def gates (b : Built) (spec : Spec) (rows : List (Nat × Decl)) : M (Option Upgradeable) :=
  rows.foldlM (init := none) fun found (line,d) => match d with
    | .upgradeable who => do
      if found.isSome then throw s!"line {line}: second upgradeable"
      let who ← locate line do
        stateOnly "who may upgrade" (← (← b.g.cast ⟨.address,none⟩ (← b.g.expr {} who)).one)
      let method := ((b.g.abi.find? (·.upgrade)).map (·.name)).getD "upgradeTo"
      let x : Upgradeable := {who, method, line}
      if spec.methods.any (·.canonical == x.signature) then throw s!"line {line}: {x.signature} is declared twice"
      return some x
    | _ => return found

/-- `was` is the old version. -/
private def upgrade (all : List Contract) (c : Contract) (was : Version) (b : Built) (p : Spec)
    (except : List String) (lines : List (Nat × Term × Term)) : M Upgrade := do
  let old := c.name
  let first := was.spec
  let (_,o) ← built all c
  let some gate := was.upgradeable | throw s!"{old} does not say who may upgrade it"
  -- Members are stored as numbers, so the old ones have to keep theirs.
  for (x,members) in o.g.enums do
    if let some now := b.g.enums.lookup x then
      unless members.isPrefixOf now do throw s!"{x} has to begin with the members it has in {old}"
  -- A line sees the definitions of the new version, but only the old state.
  let g : Globals := {b.g with tables := o.g.tables.map fun (x,t) => (s!"old.{x}",t)}
  let fields ← lines.mapM fun (line,place,t) => locate line do
    let some name := fieldName place | throw "expected a field"
    let some row := p.tables.find? (·.name == name) | throw s!"unknown field {name}"
    let some info := b.g.tables.lookup name | throw s!"unknown field {name}"
    let t := oldNames fuel t
    if row.keys.isEmpty then
      let e ← stateOnly "an upgrade" (← (← g.cast info.toShape (← g.expr {} t)).one)
      return (line,name,Carried.value (aged fuel e))
    if t matches .num 0 then return (line,name,.value (.lit 0))
    -- Nothing runs over all accounts, so what they have stays as it is.
    let whole := s!"{name} has a value for each key, so it starts with a whole field old.x or with 0"
    let some source := fieldName t | throw whole
    unless source.startsWith "old." do throw whole
    let source := (source.dropPrefix "old.").toString
    let some was := first.tables.find? (·.name == source) | throw s!"{old} has no field {source}"
    unless was.keys == row.keys && was.value == row.value && (o.g.tables.lookup source).any (g.fits info.kind ·.kind) do
      throw s!"{source} has another type in {old} than {name} has here"
    return (line,name,.table source)
  unique "line of the upgrade for" (fields.map fun (l,x,_) => (l,x))
  for t in p.tables do
    unless fields.any (·.2.1 == t.name) do throw s!"the upgrade does not say what {t.name} starts with"
  let except ← except.flatMapM fun name => do
    let ms := first.methods.filter fun m => m.name == name && m.view && p.methods.any fun m' => m'.view && m'.canonical == m.canonical
    if ms.isEmpty then throw s!"{name} is not a view of both versions"
    return ms.map (·.canonical)
  return {old := first, fields := fields.map (·.2), except, gate, number := was.number, was := was.host}

/-- A contract together with the declarations about replacing its code. -/
def versionOf (all : List Contract) : Nat → Contract → M Version
  | 0, c => throw s!"the versions of {c.name} have no first one"
  | n+1, c => do
    let spec ← contract all c
    let (rows,b) ← built all c
    let mut v : Version := {spec, upgradeable := ← gates b spec rows}
    for (line,d) in rows do
      if let .upgrade old except lines := d then
        if v.upgrade.isSome then throw s!"line {line}: second upgrade"
        let was ← locate line do
          if old == c.name then throw s!"{old} cannot be its own old version"
          let some o := all.find? (·.name == old) | throw s!"unknown contract {old}"
          locate o.line (versionOf all n o)
        let some o := all.find? (·.name == old) | throw s!"line {line}: unknown contract {old}"
        let u ← locate line (upgrade all o was b spec except lines)
        if spec.methods.any (·.canonical == u.gate.signature) then
          throw s!"line {line}: {u.gate.signature} is the method that upgrades {old}"
        v := {v with upgrade := some {u with line}}
    if let some o := spec.owes then
      if v.upgradeable.isSome || v.upgrade.isSome then
        throw s!"line {o.line}: an invariant about self.balance does not go together with upgrades yet"
    return v

def version (all : List Contract) (c : Contract) : M Version := versionOf all (all.length + 1) c

/-- The claims of a property, with the names of its contract. -/
def claims (all : List Contract) (c : Contract) (p : Spec) (x : Surface.Property) : M (List Claim) := do
  let (_,b) ← built all c
  let cs ← x.claims.flatMapM fun (line,law,free) => locate line do
    let except ← free.flatMapM fun name => do
      let ms := p.methods.filter (·.name == name)
      if ms.isEmpty then throw s!"{c.name} has no method {name}"
      if ms.all (·.view) then throw s!"{name} is a view and changes nothing"
      return ms.map (·.canonical)
    if law.aboutEther b.g then
      throw "a property says nothing about self.balance. The contract itself can, as invariant amount <= self.balance"
    return (← invariant b law).map ({line, rule := ·, except})
  if cs.isEmpty then throw s!"{x.name} is empty"
  return cs

end Resolve

/-- Read a source file. The last contract is the subject. -/
def parse (source : String) : Except String Spec := do
  let all ← Surface.parse source
  let some c := all.getLast? | throw "line 1: expected a contract"
  Resolve.unique "contract" (all.map fun c => (c.line,c.name))
  let p := (← Resolve.locate c.line (Resolve.version all c)).host
  -- The rules above guarantee this. Theorems about parsed sources use the test and not the rules.
  if p.formed then return p else throw "line 1: internal error, the specification is not well formed"

/-- Read one contract of a source by its name, wherever it stands there. For the last one this is what `parse` gives. -/
def parseNamed (name source : String) : Except String Spec := do
  let all ← Surface.parse source
  let some c := all.find? (·.name == name) | throw s!"line 1: no contract {name}"
  Resolve.unique "contract" (all.map fun c => (c.line,c.name))
  let p := (← Resolve.locate c.line (Resolve.version all c)).host
  if p.formed then return p else throw "line 1: internal error, the specification is not well formed"

/-- Read a contract with its upgrade, as the source says it. `parse` returns `host` of it. -/
def version (source : String) : Except String Version := do
  let all ← Surface.parse source
  let some c := all.getLast? | throw "line 1: expected a contract"
  Resolve.unique "contract" (all.map fun c => (c.line,c.name))
  let v ← Resolve.locate c.line (Resolve.version all c)
  if v.spec.formed && v.upgrade.all (·.old.formed) then return v
  throw "line 1: internal error, the specification is not well formed"

/-- The same for one contract by its name. `parseNamed` returns `host` of it. -/
def versionNamed (name source : String) : Except String Version := do
  let all ← Surface.parse source
  let some c := all.find? (·.name == name) | throw s!"line 1: no contract {name}"
  Resolve.unique "contract" (all.map fun c => (c.line,c.name))
  let v ← Resolve.locate c.line (Resolve.version all c)
  if v.spec.formed && v.upgrade.all (·.old.formed) then return v
  throw "line 1: internal error, the specification is not well formed"

/-- The line where a source declares the assumption `name` of its contract. Only reports use it. -/
def assumedAt (source name : String) : Option Nat := do
  let all ← (Surface.parse source).toOption
  let rows ← (Resolve.inherit all (← all.getLast?)).toOption
  rows.findSome? fun
    | (line,.assumption x ..) => if x == name then some line else none
    | _ => none

/-- A property with the specification it speaks about. -/
structure Property where
  name : String
  line : Nat := 0
  spec : Spec
  claims : List Claim
  deriving Repr, DecidableEq

/-- Read the properties of a file. The text contains the contracts too. -/
def properties (source : String) : Except String (List Property) := do
  let f ← Surface.read source
  Resolve.unique "contract" (f.contracts.map fun c => (c.line,c.name))
  Resolve.unique "property" (f.properties.map fun x => (x.line,x.name))
  f.properties.mapM fun x => Resolve.locate x.line do
    let some c := f.contracts.find? (·.name == x.contract) | throw s!"unknown contract {x.contract}"
    let p := (← Resolve.locate c.line (Resolve.version f.contracts c)).host
    let claims ← Resolve.claims f.contracts c p x
    let rules : List Invariant := claims.map fun c => ⟨c.line,c.rule⟩
    unless {p with invariants := p.invariants ++ rules : Spec}.formed do throw "internal error, the property is not well formed"
    return ⟨x.name,x.line,p,claims⟩

end Hence.Core.Spec
