import Hence.Core.Spec.Syntax
import Hence.Core.Spec.Parse
import Hence.Core.Spec.Check
import Hence.Core.Spec.Assume

/-!
From the surface tree to a specification. Names get their declarations, finite
enumerations are written out, functions and curves are replaced by their
definitions. Every rule that gives a construct its meaning is in this file.
-/
namespace Hence.Core.Spec.Resolve
open Surface (Term Type' Param Source Why Stmt Head Peer Law Decl External)

abbrev M := Except String

inductive Kind where
  | nat | bool | address | bytes32
  | text (max : Nat)
  | index (set : String)
  /-- An entity or an endpoint. -/
  | named (type : String)
  deriving DecidableEq, Repr

def Kind.print : Kind → String
  | .nat => "a number"
  | .bool => "a condition"
  | .address => "address"
  | .bytes32 => "bytes32"
  | .text n => s!"String[{n}]"
  | .index x | .named x => x

/-- The kind of a value, or of each member of a family over `set`. -/
structure Shape where
  kind : Kind
  set : Option String := none
  deriving DecidableEq, Repr

structure Val extends Shape where
  exprs : List Expr
  deriving Repr

structure Resolved extends Shape where
  ty : Ty
  wire : Wire

/-- The type as a key. Every key in a storage is a word, so there is no object whose number is not one. -/
def Resolved.word (r : Resolved) : Ty := match r.ty with
  | .uint => .word 256
  | t => t

structure PeerMethod where
  /-- The name in the source. `sig` has the one of the ABI. -/
  name : String
  sig : Signature
  inputs : List Shape
  outputs : List Shape
  /-- What the endpoint is assumed to answer. -/
  law : Expr := .lit 1

structure NamedType where
  /-- How a member is represented. -/
  key : Resolved
  isEntity : Bool
  peer : Option (List PeerMethod × Trust) := none

structure Place extends Shape where
  table : String
  keys : List Expr

structure TableInfo extends Shape where
  keys : List Kind

structure Globals where
  enums : List (String × List String) := []
  types : List (String × NamedType) := []
  interfaces : List (String × List PeerMethod) := []
  consts : List (String × Val) := []
  tables : List (String × TableInfo) := []
  events : List (String × List Shape) := []
  errors : List (String × List Shape) := []
  curves : List (String × List Param × String × List (String × Term) × Term) := []
  functions : List (String × List Param × Term) := []
  /-- Constructors of the other contracts in the file. -/
  creations : List (String × List Slot × List Shape × Bool) := []
  /-- The lines of the `abi` section. -/
  abi : List External := []
  /-- The names of the methods that others can call. -/
  entries : List String := []
  /-- The method that is being read, if it accepts no ether. -/
  unpaid : Option String := none

structure Scope where
  names : List (String × Val) := []
  /-- The number of values bound so far. -/
  depth : Nat := 0
  /-- Names that ended with their block. They only serve a message. -/
  ended : List String := []

/-- The methods that a call leaves open. -/
def Globals.opened (g : Globals) : Option (List String) → M (List String)
  | none => return g.entries
  | some xs => do
    for x in xs do unless g.entries.contains x do throw s!"there is no external method {x} that could stay open during the call"
    return g.entries.filter xs.contains

def fuel : Nat := 512

def locate {α} (line : Nat) (m : M α) : M α :=
  m.mapError fun e => if e.startsWith "line " then e else s!"line {line}: {e}"

/- ## Types -/

/-- The length of a list or a text. Without a limit the reader would not end for a slip such as an address in its place. -/
def length (n : Nat) : M Nat := do
  unless 0 < n && n ≤ 65536 do throw s!"a list or a text has a length from 1 to 65536, and not {n}. More values are a relation with a number as its key"
  return n

def Globals.size (g : Globals) (set : String) : M Nat :=
  match g.enums.lookup set with
  | some xs => pure xs.length
  | none => match Surface.number set with
    | some n => length n
    | none => throw (if (g.types.lookup set).any (·.isEntity) then
        s!"{set} is an entity. Only an invariant covers all its records, as in `each x: {set}, …`" else s!"unknown enumeration {set}")

private def bits (pre s : String) : Option Nat := do
  guard (s.startsWith pre)
  let n ← Surface.number (s.drop pre.length).toString
  guard (n % 8 == 0 && 8 ≤ n && n ≤ 256)
  return n

/-- Let a value travel as the ABI type `want`. The wires that carry the same numbers are
    the only choice, so this cannot change what a method computes. -/
def travel (peer : Bool) (want : String) (s : Slot) : M Slot := do
  let words := (List.range 32).flatMap fun k => [Wire.uint (8*k+8),.int (8*k+8)]
  let wires : List Wire := match s.wire with
    | .uint _ => words ++ (List.range 31).map (Wire.bytes <| · + 1) ++ [.bytes32] ++ (if s.ty == .uint then [.pair] else [])
    | .bool => .bool :: (if peer then [.ack] else [])
    | w => [w]
  let print (w : Wire) := {s with wire := w}.abi ++ if w == .ack then "?" else ""
  let some w := wires.find? (print · == want) | throw s!"{s.abi} cannot travel as {want}"
  return {s with wire := w}

def travels (peer : Bool) (wants : List String) (slots : List Slot) : M (List Slot) := do
  unless wants.length == slots.length do throw "the abi section lists another number of values"
  (wants.zip slots).mapM fun (w,s) => travel peer w s

/-- The line of the `abi` section for a method or an event. The number of values tells
    methods of the same name apart. -/
def Globals.outside (g : Globals) (event : Bool) (name : String) (count : Nat) : Option External :=
  g.abi.find? fun x => x.event == event && x.name == name && x.inputs.length == count

/-- The slots of a method after its line in the `abi` section. -/
def Globals.travels (g : Globals) (peer : Bool) (name : String) (inputs outputs : List Slot) :
    M (List Slot × List Slot) := do
  let some x := g.outside false name inputs.length | return (inputs,outputs)
  locate x.line do
    return (← Resolve.travels false (x.inputs.map (·.2)) inputs,
      ← match x.outputs with | some ws => Resolve.travels peer ws outputs | none => pure outputs)

def Globals.resolve (g : Globals) (t : Type') : M Resolved := do
  let base : Resolved ← match t.name with
    | "UInt" => pure ⟨⟨.nat,none⟩,.uint,.uint 256⟩
    | "address" => pure ⟨⟨.address,none⟩,.address,.address⟩
    | "bool" => pure ⟨⟨.bool,none⟩,.bool,.bool⟩
    | "bytes32" => pure ⟨⟨.bytes32,none⟩,.bytes32,.bytes32⟩
    | "String" => match t.size.bind Surface.number with
      | some n => let n ← length n; return ⟨⟨.text n,none⟩,.text n,.string⟩
      | none => throw "a text has a greatest length, such as String[64]"
    | name => match bits "uint" name, g.enums.lookup name, g.types.lookup name with
      | some n, _, _ => pure ⟨⟨.nat,none⟩,.word n,.uint n⟩
      | _, some xs, _ => pure ⟨⟨.index name,none⟩,.index xs.length,.uint 256⟩
      | _, _, some n => pure {n.key with kind := .named name}
      | _, _, _ => throw (if name == "bytes" then "data of any length cannot be passed on yet, so there is no type bytes"
        else if name == "Nat" then "there is no type Nat. Write UInt, it has every natural number"
        else if name == "string" then "a text has a greatest length, such as String[64]"
        else if (bits "int" name).isSome then s!"no number has a sign, so there is no type {name}. Declare UInt, and \
          write {name} in the abi section if the value travels as this type"
        else s!"unknown type {name}")
  if let some set := t.size then let _ ← g.size set
  return {base with set := t.size}

private def unlimited (t : Type') : M Resolved :=
  throw s!"{t.name} sets no limit here. Write UInt, and state the limit in a `require` or an invariant"

/-- The type of a name that only stands for a value: a `let` or a parameter of a function, transition or curve.
    Nothing compares the value with a limit there, so a type that promises one is refused. -/
def Globals.naming (g : Globals) (t : Type') : M Resolved := do
  let r ← g.resolve t
  if let (.nat,.word _) := (r.kind,r.ty) then unlimited t else return r

/-- The type of a key. Nothing compares a key with a limit either, and `each x: E, …` would leave out the entries
    beyond it. No key of 2^256 and above has a place in the storage, so `uint256` promises nothing more than `UInt`. -/
def Globals.keyed (g : Globals) (t : Type') : M Resolved := do
  let r ← g.resolve t
  if let .text _ := r.kind then throw s!"a text cannot be a key. Use bytes32, or a number with the text in a field"
  if let some n := t.size then throw s!"a key is one value, and {t.name}[{n}] is a list. Give the relation one key more for the place in the list"
  if let (.nat,.word n) := (r.kind,r.ty) then if n < 256 then unlimited t else return r
  else return r

/-- A type keeps its name, and `_` is no name at all. -/
def usable (name : String) : M Unit := do
  if name == "_" then throw "_ stands for a result that nobody needs, as in let _ = f(). It is not a name"
  if ["UInt","address","bool","bytes32","String"].contains name || (bits "uint" name).isSome then
    throw s!"{name} is a type, choose another name"

/-- Refuse a wrong type also if nobody uses the name. -/
def Globals.checkNames (g : Globals) (ps : List Param) : M Unit :=
  ps.forM fun p => do
    usable p.name
    p.type.forM fun t => discard (g.naming t)

def Globals.slot (g : Globals) (name : String) (r : Resolved) : M Slot := do
  return ⟨name,r.ty,r.wire,← r.set.mapM g.size⟩

private def required (p : Param) : M Type' :=
  match p.type with | some t => pure t | none => throw s!"{p.name} has no type"

def Globals.signature (g : Globals) (ps : List Param) : M (List Slot × List Shape) := do
  let rs ← ps.mapM fun p => do return (p.name, ← g.resolve (← required p))
  return (← rs.mapM fun (x,r) => g.slot x r, rs.map (·.2.toShape))

/-- An entity is its key with a name, and an endpoint is an address with a name. -/
def Globals.root (g : Globals) : Kind → Kind
  | .named x => match g.types.lookup x with
    | some n => n.key.kind
    | none => .named x
  | k => k

/-- A record or an endpoint can stand for its key. An address may be used as an endpoint only when nothing is
    claimed about its code. -/
def Globals.fits (g : Globals) (want have' : Kind) : Bool :=
  want == have' || want == g.root have' || match want, have' with
    | .named x, _ => g.root have' == .address && match g.types.lookup x with
      | some {isEntity := false, peer := some (_,.abi), ..} => true
      | _ => false
    | .text m, .text n => n ≤ m
    | _, _ => false

/-- The type of a value that is one of two. An endpoint and an address give an address, because
    nothing is known about the code there. -/
def Globals.either (g : Globals) (a b : Shape) : Option Shape := do
  guard (a.set == b.set)
  let kind ← [a.kind,b.kind,g.root a.kind].find? fun k => g.fits k a.kind && g.fits k b.kind
  return {a with kind}

/- ## Expressions -/

/-- Closed arithmetic is computed at once, unless the result is huge. -/
def compute (o : Op) (x y : Expr) : Expr :=
  match o, x, y with
  | .pow, .lit a, .lit b => if a.log2 * b < 4096 then .lit (a^b) else .op o x y
  | .add, .lit a, .lit b => .lit (a+b)
  | .mul, .lit a, .lit b => .lit (a*b)
  | .mul, .lit 1, e | .mul, e, .lit 1 => e
  | .sub, .lit a, .lit b => if b ≤ a then .lit (a-b) else .op o x y
  | .div, .lit a, .lit b => if b = 0 then .op o x y else .lit (a/b)
  | _, _, _ => .op o x y

def Val.one (v : Val) : M Expr :=
  match v.set, v.exprs with
  | none, [e] => pure e
  | _, _ => throw "expected a single value"

def Val.nat (v : Val) : M Expr := do
  unless v.kind == .nat do throw "expected a number"
  v.one

def Val.bool (v : Val) : M Expr := do
  unless v.kind == .bool do throw "expected a condition"
  v.one

def value (k : Kind) (e : Expr) : Val := ⟨⟨k,none⟩,[e]⟩

/-- How to write the empty value of a type, for somebody who wrote 0. -/
def emptyValue (k : Kind) (v : Val) : String :=
  match k, v.kind, v.exprs with
  | .address, .nat, [.lit 0] => ". The empty address is `zero`"
  | .bytes32, .nat, [.lit 0] => ". The empty bytes32 is `bytes32(\"\")`"
  | .bytes32, .nat, [.lit _] => ". A bytes32 is written as 0x with 64 hexadecimal digits"
  | _, _, _ => ""

/-- How many values there are, in the words of a message. -/
def shaped : Option String → String
  | none => "a single value"
  | some set => if (Surface.number set).isSome then s!"a list of {set} values" else s!"one value for each member of {set}"

/-- Use a value where `want` is expected. A literal can stand for a member of a finite set. -/
def Globals.cast (g : Globals) (want : Shape) (v : Val) : M Val := do
  -- A written list `[a, b, c]` has no enumeration of its own.
  let same ← match want.set, v.set with
    | none, none => pure true
    | some a, some b => if a == b then pure true else
      pure ((Surface.number b).isSome && (← g.size a) == (← g.size b))
    | _, _ => pure false
  unless same do throw s!"expected {shaped want.set}, found {shaped v.set}"
  if let (.index set, .nat, [.lit n]) := (want.kind,v.kind,v.exprs) then
    let size ← g.size set
    unless n < size do throw s!"the index {n} is too large, the last one is {size-1}"
    return {v with toShape := want}
  if let (.index set, .nat) := (want.kind,v.kind) then
    throw (if (Surface.number set).isSome then "the index of a list has to be written out, such as x[0]. To choose with a value, use an enum in place of the length"
      else s!"expected a member of {set}, found a number. Declare the value with the type {set}")
  unless g.fits want.kind v.kind do throw s!"expected {want.kind.print}, found {v.kind.print}{emptyValue want.kind v}"
  return {v with toShape := want}

def Globals.comparable (g : Globals) (a b : Val) : Bool :=
  g.root a.kind == g.root b.kind || match a.kind, b.kind with
    | .text _, .text _ => true
    | _, _ => false

/-- The member of a family at a computed index. -/
def pick (i : Expr) (es : List Expr) : Expr :=
  match i with
  | .lit n => es[n]?.getD (.lit 0)
  | _ => match es.reverse with
    | [] => .lit 0
    | last :: more => if more.all (· == last) then last else (more.reverse.zipIdx).foldr (fun (e,k) rest => .ite (.op .eq i (.lit k)) e rest) last

def Globals.load (g : Globals) (p : Place) : M Val := do
  match p.set with
  | none => return ⟨p.toShape,[.read p.table p.keys]⟩
  | some set => return ⟨p.toShape,(List.range (← g.size set)).map fun k => .read p.table (p.keys ++ [.lit k])⟩

private def comparison : String → Option (Expr → Expr → Expr)
  | "==" => some (.op .eq)
  | "!=" => some .ne
  | "<" => some (.op .lt)
  | "<=" => some (.op .le)
  | ">" => some fun x y => .op .lt y x
  | ">=" => some fun x y => .op .le y x
  | _ => none

private def arithmetic : String → Option Op
  | "+" => some .add | "-" => some .sub | "*" => some .mul
  | "/" => some .div | "%" => some .mod | "^" => some .pow
  | _ => none

/-- A printable ASCII string, left aligned in 32 bytes. -/
def bytes32 (s : String) : M Nat := do
  unless s.length ≤ 32 do throw "bytes32 holds at most 32 characters"
  return s.toList.foldl (fun n c => 256*n + c.toNat) 0 * 256^(32 - s.length)

def counted (n : Nat) (what : String) : String := s!"{n} {what}{if n == 1 then "" else "s"}"

/-- The arguments of a function or curve, as its parameters call them. A parameter without a type takes any value. -/
def Globals.given (g : Globals) (f : String) (ps : List Param) (vs : List Val) : M (List Val) := do
  unless vs.length == ps.length do throw s!"{f} takes {counted ps.length "argument"}, found {vs.length}"
  (ps.zip vs).mapM fun (p,v) => match p.type with
    | none => pure v
    | some t => do
      let r ← g.naming t
      (g.cast r.toShape v).mapError fun e => s!"argument {p.name} of {f}: {e}"

/-- What to write in place of `treasury.shares` if the field `treasury` holds a record. -/
def Globals.held (g : Globals) (sc : Scope) : Term → Option String
  | .field (.name x) f => do
    guard (sc.names.lookup x).isNone
    let info ← g.tables.lookup x
    let .named type := info.kind | none
    guard (info.keys.isEmpty && (g.tables.lookup s!"{type}.{f}").isSome)
    return s!"the field {x} holds a record of {type}, so write {type}({x}).{f}"
  | .at t _ => g.held sc t
  | _ => none

/-- Only the members of an enum stand in square brackets, and no keys. -/
def Globals.bracket (g : Globals) (sc : Scope) : Term → Except String Unit
  | .name x =>
    if (sc.names.lookup x).isNone && g.tables.any fun (t,i) => t.startsWith s!"{x}." || t == x && !i.keys.isEmpty then
      throw s!"a key stands in parentheses, as in {x}(…)"
    else pure ()
  | _ => pure ()

/-- The value of a term made of numbers and constants. -/
def Globals.fixed (g : Globals) (sc : Scope) : Nat → Term → Option Nat
  | n+1, t => match t with
    | .num k | .hex _ k => some k
    | .name x => if (sc.names.lookup x).isSome then none else match g.consts.lookup x with
      | some ⟨_,[.lit k]⟩ => some k
      | _ => none
    | .bin op x y => do match compute (← arithmetic op) (.lit (← g.fixed sc n x)) (.lit (← g.fixed sc n y)) with
      | .lit k => some k
      | _ => none
    | _ => none
  | 0, _ => none

/-- `1 / 10 * y` is 0 for every `y`. The message says how to write what was meant. -/
def Globals.vanishes (g : Globals) (sc : Scope) (t y : Term) : Option String := do
  let .bin "/" a b := t | none
  let (k,d) := (← g.fixed sc fuel a,← g.fixed sc fuel b)
  if k = 0 || d ≤ k then none else
  let whole := match y with | .name y => y | _ => "x"
  let first := if k = 1 then whole else s!"{whole} * {k}"
  return s!"{k} / {d} is 0, because a quotient is rounded down. Multiply first: {first} / {d}"

/-- What the reader says to every place where a sum over records cannot stand. -/
def oneSum : String :=
  "a sum over records stands in an invariant, alone on one side of ==, as in sum(Member.shares) == total, or alone before <= self.balance. \
    For a limit, keep the sum in a field and limit that field, total <= 100"

/-- Whether `how x in set` goes over records or over all values of a type, and not over the members of an `enum`. -/
def Globals.many (g : Globals) (set : String) : Bool := (g.enums.lookup set).isNone && (Surface.number set).isNone

/-- Nothing in the file has the name `f`. -/
def unknown (f : String) : String :=
  if f == "sum" then oneSum
  else if ["hash","keccak256","keccak","sha256","sha3"].contains f then s!"unknown function {f}, the language has no hash function yet"
  else if f == "max" then "there is no function max. Write if a > b then a else b"
  else if f == "min" then "there is no function min. Write if a < b then a else b"
  else if f == "address" then "address(…) has no meaning. 0x with 40 hexadecimal digits is an address, self is this contract and zero the empty address"
  else s!"unknown function or transition {f}, a transition is declared before it is used"

/-- A curve is the end of a condition, so the reader needs to know on which side of it the condition holds. -/
def notCurve (name : String) : String :=
  s!"the curve {name} needs a condition with >= or <= that holds from the described number on, such as r^2 >= a for the root of a"

mutual
def Globals.term (g : Globals) (sc : Scope) : Nat → Term → M Val
  | 0, _ => throw Surface.tooLong
  | n+1, t => do
    if let some p ← g.place sc n t then return ← g.load p
    match t with
    | .num k => return value .nat (.lit k)
    | .address k => return value .address (.lit k)
    | .hex 64 k => return value .bytes32 (.lit k)
    | .hex _ k => return value .nat (.lit k)
    | .text s => return value (.text s.length) (.lit (pack (s.toList.map Char.toNat)))
    | .name "true" => return value .bool (.lit 1)
    | .name "false" => return value .bool (.lit 0)
    | .name "zero" => return value .address (.lit 0)
    | .name "self" => return value .address (.ctx .self)
    | .field (.name "self") "balance" => return value .nat (.ctx .balance)
    | .name "caller" => return value .address (.ctx .sender)
    | .name "now" => return value .nat (.ctx .time)
    | .name "paid" =>
      if let some f := g.unpaid then
        throw s!"{if f == "constructor" then "the constructor" else f} accepts no ether, so paid is always 0 in it. Declare it as payable, or leave paid out"
      return value .nat (.ctx .value)
    | .name x => match sc.names.lookup x, g.consts.lookup x with
      | some v, _ | none, some v => return v
      | _, _ =>
        if let some (table,_) := g.tables.find? (·.1.startsWith s!"{x}.") then
          throw s!"{x} is a whole record and not a value. Name one of its fields, such as {table}"
        if sc.ended.contains x then
          throw s!"{x} was declared inside of a branch or a loop and ended with it. Declare it before, such as let {x} = if c then a else b"
        throw s!"unknown name {x}"
    | .field (.name set) x =>
      let some xs := g.enums.lookup set | throw (match set, x with
        | "msg", "sender" | "tx", "origin" => s!"write caller in place of {set}.{x}"
        | "msg", "value" => "write paid in place of msg.value"
        | "block", "timestamp" => "write now in place of block.timestamp"
        | _, _ => (g.held sc t).getD s!"unknown field {x}")
      let some k := xs.idxOf? x | throw s!"{set} has no member {x}"
      return value (.index set) (.lit k)
    | .field _ x => throw s!"unknown field {x}"
    | .at t i =>
      g.bracket sc t
      let v ← g.term sc n t
      let some set := v.set | throw "only a list or a value with an enum in its type has an index"
      let i ← g.cast ⟨.index set,none⟩ (← g.term sc n i)
      return value v.kind (pick (← i.one) v.exprs)
    | .app "bytes32" [.text s] => return value .bytes32 (.lit (← bytes32 s))
    | .app "bytes32" _ => throw "bytes32(…) takes a text in quotes. Other bytes are written as 0x with 64 hexadecimal digits"
    | .app f args =>
      if let some (ps,body) := g.functions.lookup f then
        let vs ← g.given f ps (← args.mapM (g.term sc n))
        return ← g.term {names := (ps.map (·.name)).zip vs, depth := sc.depth} n body
      if (g.curves.lookup f).isSome then throw s!"compare {f}(…) with a number"
      let some type := g.types.lookup f | throw (unknown f)
      let [a] := args | throw s!"{f} takes 1 argument, found {args.length}"
      let v ← g.term sc n a
      unless g.root v.kind == type.key.kind do throw s!"wrong argument to {f}"
      if let some (_,trust) := type.peer then
        unless trust == .abi do throw s!"an arbitrary address is not a certified {f}"
      return value (.named f) (← v.one)
    | .invoke .. => throw "write `call` before an external call"
    | .not x => return value .bool (.not (← (← g.term sc n x).bool))
    | .ite c x y =>
      let c ← (← g.term sc n c).bool
      let x ← g.term sc n x
      let y ← g.term sc n y
      let some shape := g.either x.toShape y.toShape | throw "the two branches have different types"
      return ⟨shape,x.exprs.zipWith (.ite c) y.exprs⟩
    | .bin "&&" x y => return value .bool (.and (← (← g.term sc n x).bool) (← (← g.term sc n y).bool))
    | .bin "||" x y => return value .bool (.or (← (← g.term sc n x).bool) (← (← g.term sc n y).bool))
    | .bin op x y =>
      if let some compare := comparison op then
        -- `curve(…) <= d` says that the condition of the curve holds at `d`.
        if let some (more,less) ← g.sides sc n x y then return value .bool (compare less more)
        if let some (more,less) ← g.sides sc n y x then return value .bool (compare more less)
        let x ← g.term sc n x
        let y ← g.term sc n y
        let (x,y) ← match x.kind, y.kind with
          | .index _, .nat => pure (x, ← g.cast x.toShape y)
          | .nat, .index _ => pure (← g.cast y.toShape x, y)
          | _, _ => pure (x,y)
        unless g.comparable x y do
          throw s!"{x.kind.print} and {y.kind.print} cannot be compared{emptyValue x.kind y}{emptyValue y.kind x}"
        unless op == "==" || op == "!=" || x.kind == .nat || y.kind == .nat do throw "only numbers are ordered"
        return value .bool (compare (← x.one) (← y.one))
      let some o := arithmetic op | throw s!"unknown operator {op}"
      if op == "*" then
        if let some told := (g.vanishes sc x y).orElse fun _ => g.vanishes sc y x then throw told
      if let some told := g.vanishes sc (.bin op x y) (.name "x") then throw told
      let x ← g.term sc n x
      let y ← g.term sc n y
      unless x.kind == .nat && y.kind == .nat do throw s!"{op} needs numbers"
      -- Arithmetic on families is member by member.
      match x.set, y.set with
      | some a, some b =>
        unless a == b do throw s!"{op} cannot join {shaped a} and {shaped b}"
        return {x with exprs := x.exprs.zipWith (compute o) y.exprs}
      | some _, none => return {x with exprs := x.exprs.map (compute o · (y.exprs.headD (.lit 0)))}
      | none, some _ => return {y with exprs := y.exprs.map (compute o (x.exprs.headD (.lit 0)))}
      | none, none => return value .nat (compute o (← x.one) (← y.one))
    | .over how x set body =>
      usable x
      if how == "sum" && g.many set && (g.resolve ⟨set,none⟩).isOk then throw oneSum
      let vs ← (List.range (← g.size set)).mapM fun k => do
        unless (sc.names.lookup x).isNone do throw s!"{x} is already defined"
        g.term {sc with names := (x,value (.index set) (.lit k)) :: sc.names} n body
      if how == "each" then
        let some v := vs.head? | throw s!"{set} is empty"
        return ⟨⟨v.kind,some set⟩,← vs.mapM (·.one)⟩
      let es ← vs.mapM (·.nat)
      let (o,unit) := if how == "sum" then (Op.add,0) else (Op.mul,1)
      return value .nat (match es with
        | [] => .lit unit
        | e :: es => es.foldl (compute o) e)
    | .vector xs =>
      let vs ← xs.mapM (g.term sc n)
      let some v := vs.head? | throw "empty list"
      unless vs.all (·.kind == v.kind) do throw "list members have different types"
      return ⟨⟨v.kind,some (toString xs.length)⟩,← vs.mapM (·.one)⟩
    | .tuple _ => throw "a tuple can only be returned"

/-- Both sides of the condition of `curve` at the given level, the one that has to be larger first. -/
def Globals.sides (g : Globals) (sc : Scope) : Nat → Term → Term → M (Option (Expr × Expr))
  | 0, _, _ => throw Surface.tooLong
  | n+1, curve, level => do
    let .app f args := curve | return none
    let some (ps,d,lets,equation) := g.curves.lookup f | return none
    let vs ← g.given f ps (← args.mapM (g.term sc n))
    let at' ← (← g.term sc n level).nat
    let mut inner : Scope := {names := (d,value .nat at') :: (ps.map (·.name)).zip vs, depth := sc.depth}
    for (x,t) in lets do
      inner := {inner with names := (x,← g.term inner n t) :: inner.names}
    let (more,less) ← match equation with
      | .bin ">=" x y => pure (x,y)
      | .bin "<=" x y => pure (y,x)
      | _ => throw (notCurve f)
    return some (← (← g.term inner n more).nat, ← (← g.term inner n less).nat)

/-- A place that can be updated. `none` if the term has another form. -/
def Globals.place (g : Globals) (sc : Scope) : Nat → Term → M (Option Place)
  | 0, _ => throw Surface.tooLong
  | n+1, t => do
    let table (name : String) (args : List Val) : M (Option Place) := do
      let some info := g.tables.lookup name | return none
      unless args.length == info.keys.length do throw s!"{name} has {info.keys.length} keys"
      let keys ← (args.zip info.keys).mapM fun (v,k) => do (← g.cast ⟨k,none⟩ v).one
      return some ⟨info.toShape,name,keys⟩
    match t with
    | .name x => if (sc.names.lookup x).isSome then return none else table x []
    | .app r args =>
      let some info := g.tables.lookup r | return none
      if info.keys.isEmpty then throw s!"{r} is a field and has no keys, so write {r} without parentheses"
      table r (← args.mapM (g.term sc n))
    | .field (.app r args) f =>
      if (g.tables.lookup s!"{r}.{f}").isSome && (g.types.lookup r).isNone then
        return ← table s!"{r}.{f}" (← args.mapM (g.term sc n))
      let v ← g.term sc n (.app r args)
      let .named type := v.kind | return none
      table s!"{type}.{f}" [v]
    | .field (.name x) f =>
      let some v := sc.names.lookup x | return none
      let .named type := v.kind | return none
      let some p ← table s!"{type}.{f}" [v] | throw s!"{type} has no field {f}"
      return some p
    | .field t f =>
      let v ← g.term sc n t
      let .named type := v.kind | return none
      table s!"{type}.{f}" [v]
    | .at t i =>
      g.bracket sc t
      let some p ← g.place sc n t | return none
      let some set := p.set | throw "only a list or a value with an enum in its type has an index"
      let i ← g.cast ⟨.index set,none⟩ (← g.term sc n i)
      return some {p with set := none, keys := p.keys ++ [← i.one]}
    | _ => return none
end

/- ## Statements -/

structure Transition where
  name : String
  params : List Param
  body : List Stmt

structure Mode where
  g : Globals
  view : Bool := false

/-- The values handed over by `return`. `none` if a block never returns. -/
abbrev Returned := Option (List Shape)

def Globals.expr (g : Globals) (sc : Scope) (t : Term) : M Val := g.term sc fuel t

def Scope.bind (sc : Scope) (g : Globals) (x : String) (v : Val) : M Scope := do
  usable x
  if (sc.names.lookup x).isSome || (g.consts.lookup x).isSome || (g.tables.lookup x).isSome then
    throw s!"{x} is already defined"
  return {sc with names := (x,v) :: sc.names}

/-- Give names to the next values without computing anything. -/
def Globals.fresh (g : Globals) (sc : Scope) (shapes : List Shape) : M (List Val × Scope) := do
  let mut depth := sc.depth
  let mut vs := []
  for s in shapes do
    let n ← match s.set with | none => pure 1 | some set => g.size set
    vs := ⟨s,(List.range n).map fun k => .var (depth+k)⟩ :: vs
    depth := depth + n
  return (vs.reverse,{sc with depth})

private def conjuncts : Nat → Term → List Term
  | n+1, .bin "&&" x y => conjuncts n x ++ conjuncts n y
  | _, t => [t]

private def choiceOf : String → Choice
  | "min" => .least | "max" => .greatest | _ => .only

def Globals.arguments (g : Globals) (sc : Scope) (what : String) (shapes : List Shape) (args : List Term) :
    M (List Expr) := do
  unless args.length == shapes.length do throw s!"{what} takes {counted shapes.length "argument"}, found {args.length}"
  return (← (args.zip shapes).mapM fun (a,s) => do g.cast s (← g.expr sc a)).flatMap (·.exprs)

abbrev Wrap := Body → Body

private def steps (line : Nat) (ss : List Step) : Wrap := fun rest => ss.foldr (.step line []) rest

/-- Members of a family `x` are called `x[0]`, `x[1]` and so on. -/
private def labels (names : List String) (vs : List Val) : List String :=
  (names.zip vs).flatMap fun (x,v) => match v.set with
    | none => [x]
    | some _ => (List.range v.exprs.length).map fun k => s!"{x}[{k}]"

private def binds (line : Nat) (names : List String) (es : List Expr) : Wrap := fun rest =>
  (es.zipIdx).foldr (fun (e,k) rest => .step line (names[k]?).toList (.bind e) rest) rest

/-- Put `rest` at the end of a block without `return`. -/
def Body.then (rest : Body) : Body → Body
  | .stop => rest
  | .ret es => .ret es
  | .step l xs s b => .step l xs s (Body.then rest b)
  | .branch l c a b k => .branch l c a b (Body.then rest k)
  | .inline l x xs es a k => .inline l x xs es a (Body.then rest k)

/-- What stands behind `else`. -/
def Globals.reason (g : Globals) (sc : Scope) : Option Why → M Reason
  | none => return .empty
  | some {text := some s, ..} => return .text s
  | some {invalid := true, ..} => return .invalid
  | some {its := true, ..} => return .passed
  | some w => do
    let some shapes := g.errors.lookup w.name | throw s!"unknown error {w.name}"
    return .error w.name (← g.arguments sc w.name shapes w.args)

/-- Replace the last `return` of a block by bindings. -/
def Body.yield (line : Nat) (name : String) : Body → M (Wrap)
  | .stop => throw "expected a return"
  | .ret es => pure (binds line [name] es)
  | .step l xs s b => do let w ← Body.yield line name b; return fun rest => .step l xs s (w rest)
  | .branch l c a b k => do
    if a.returns || b.returns then throw s!"line {l}: a member of a family returns only at its end"
    let w ← Body.yield line name k
    return fun rest => .branch l c a b (w rest)
  | .inline l x xs es a k => do let w ← Body.yield line name k; return fun rest => .inline l x xs es a (w rest)

/-- The names that a statement declares, also in the blocks inside of it. -/
def declared : Nat → Stmt → List String
  | n+1, .branch _ _ yes no => (yes ++ no).flatMap (declared n)
  | n+1, .each _ _ _ body => body.flatMap (declared n)
  | _, .bind _ xs _ _ => xs
  | _, .gather _ x .. => [x]
  | _, _ => []

mutual
/-- Evaluate a right-hand side. The flag tells whether the results are already variables. -/
def source (m : Mode) (defs : List Transition) (sc : Scope) (line : Nat) (names : List String := []) :
    Nat → Source → M (Wrap × Scope × List Val × Bool)
  | 0, _ => throw "transitions are nested too deeply"
  | n+1, s => do
    let g := m.g
    match s with
    | .term (.app f args) =>
      let tr :: earlier := defs.dropWhile (·.name != f) |
        return (id,sc,[← g.expr sc (.app f args)],false)
      let (_,shapes) ← g.signature tr.params
      let es ← g.arguments sc f shapes args
      let (vs,start) ← g.fresh {} shapes
      let mut inner := start
      for (p,v) in tr.params.zip vs do inner ← inner.bind g p.name v
      let (body,out,_) ← block m earlier inner n tr.body
      if out.isSome && body.falls then throw s!"{f} does not return a value on every path"
      let (rs,sc) ← g.fresh sc (out.getD [])
      return (.inline line f (labels names rs) es body,sc,rs,true)
    | .term (.tuple ts) => return (id,sc,← ts.mapM (g.expr sc),false)
    | .term t => return (id,sc,[← g.expr sc t],false)
    | .choose _ _ => throw "`?` needs a name and a condition"
    | .call t payment during why =>
      let .invoke target f args := t | throw "expected call peer.method(…)"
      let target ← g.expr sc target
      let .named type := target.kind | throw "expected an endpoint"
      let some (methods,trust) := (g.types.lookup type).bind (·.peer) | throw s!"{type} has no interface"
      let some p := methods.find? fun p => p.name == f && p.inputs.length == args.length
        | throw s!"{type} has no method {f} with {counted args.length "argument"}"
      if m.view && !p.sig.view then throw s!"a view cannot call {f}"
      let during ← g.opened during
      if m.view && !during.isEmpty then throw "a view needs no during, because the other views stay open anyway"
      if payment.isSome && !p.sig.payable then throw s!"{f} does not accept ether"
      let es ← g.arguments sc f p.inputs args
      let pay ← match payment with
        | some t => do (← g.expr sc t).nat
        | none => pure (.lit 0)
      let (vs,next) ← g.fresh sc p.outputs
      let trust := match trust with | .assumed x _ => .assumed x p.law | t => t
      return (.step line (labels names vs) (.call (← target.one) p.sig es pay trust during (← g.reason sc why)),next,vs,true)
    | .create name args payment why =>
      if m.view then throw "a view cannot create a contract"
      let some (slots,shapes,payable) := g.creations.lookup name | 
        throw s!"unknown contract {name}. A contract can create only those that are declared before it or imported, so never itself, also not through others"
      if payment.isSome && !payable then throw s!"{name} does not accept ether"
      let es ← g.arguments sc name shapes args
      let pay ← match payment with
        | some t => do (← g.expr sc t).nat
        | none => pure (.lit 0)
      let (vs,next) ← g.fresh sc [⟨.address,none⟩]
      return (.step line (labels names vs) (.create name slots es pay (← g.reason sc why)),next,vs,true)

/-- One statement other than `return`. -/
def statement (m : Mode) (defs : List Transition) (sc : Scope) : Nat → Stmt → M (Wrap × Scope × Returned)
  | 0, _ => throw Surface.tooMany
  | n+1, s => do
    let g := m.g
    let writable : M Unit := if m.view then throw "a view cannot change anything" else pure ()
    match s with
    | .bind line [x] type (.choose how (some test)) =>
      if type.isSome then throw "a chosen number needs no type"
      if x == "_" then throw "a chosen number needs a name"
      let inner ← sc.bind g x (value .nat (.var sc.depth))
      let test ← (← g.expr inner test).bool
      return (.step line [x] (.choose (choiceOf how) test),{inner with depth := sc.depth+1},none)
    | .bind line xs type rhs =>
      let unnamed := xs.all (· == "_")
      let (w,sc,vs,bound) ← source m defs sc line (if unnamed then [] else xs) n rhs
      if unnamed && !bound then throw "this statement has no effect"
      if xs == ["_"] then return (w,sc,none)
      unless xs.length == vs.length do throw s!"{counted xs.length "name"} for {counted vs.length "value"}"
      let vs ← match type, vs with
        | some t, [v] => do pure [← g.cast (← g.naming t).toShape v]
        | none, vs => pure vs
        | _, _ => throw "one type for several values"
      let (names,next,es) ← if bound then pure (vs,sc,[]) else do
        let (names,next) ← g.fresh sc (vs.map (·.toShape))
        pure (names,next,vs.flatMap (·.exprs))
      let mut out := next
      for (x,v) in xs.zip names do unless x == "_" do out ← out.bind g x v
      return (w ∘ binds line (labels xs vs) es,out,none)
    | .gather line x type i set body =>
      let mut wrap : Wrap := id
      let mut inner := sc
      let mut kinds := []
      let mut es := []
      for k in List.range (← g.size set) do
        let start ← inner.bind g i (value (.index set) (.lit k))
        let (b,out,depth) ← block m defs start n body
        let some [⟨kind,none⟩] := out | throw "each member needs one value"
        let w ← Body.yield line s!"{x}[{k}]" b
        let before := wrap
        wrap := fun rest => before (w rest)
        kinds := kinds ++ [kind]
        es := es ++ [Expr.var depth]
        inner := {inner with depth := depth+1}
      let some kind := kinds.head? | throw s!"{set} is empty"
      let v : Val := ⟨⟨kind,some set⟩,es⟩
      let v ← match type with
        | some t => g.cast (← g.naming t).toShape v
        | none => pure v
      return (wrap,← inner.bind g x v,none)
    | .each _ i set body =>
      let sc := {sc with ended := body.flatMap (declared n) ++ sc.ended}
      let mut wrap : Wrap := id
      let mut depth := sc.depth
      for k in List.range (← g.size set) do
        let start ← {sc with depth}.bind g i (value (.index set) (.lit k))
        let (b,out,d) ← block m defs start n body
        if out.isSome then throw "a return inside each"
        let before := wrap
        wrap := fun rest => before (Body.then rest b)
        depth := d
      return (wrap,{sc with depth},none)
    | .require line test why =>
      let reason ← g.reason sc why
      let asks := if let .term (.app f _) := test then defs.any (·.name == f) else !(test matches .term _)
      match asks, test with
      | false, .term t =>
        let tests ← (conjuncts fuel t).mapM fun t => do (← g.expr sc t).bool
        return (steps line (tests.map (.require · reason)),sc,none)
      | _, test =>
        let (w,next,vs,_) ← source m defs sc line [] n test
        let [v] := vs | throw "expected a condition"
        return (w ∘ steps line [.require (← v.bool) reason],next,none)
    | .assign line place op rhs =>
      writable
      let some p ← g.place sc fuel place | throw (match place with
        | .name x =>
          if (sc.names.lookup x).isSome then
            s!"{x} names a value that never changes. Write let {x} = if … then … else …, or give the new value another name"
          else if (g.consts.lookup x).isSome || (g.types.lookup x).isSome || (g.enums.lookup x).isSome || (g.functions.lookup x).isSome then "only state can be assigned"
          else s!"unknown name {x}"
        | _ => (g.held sc place).getD "only state can be assigned")
      match op, rhs with
      | "=", .choose how test =>
        unless p.kind == .nat && p.set.isNone do throw "only a number can be unknown"
        let named ← match place with
          | .name x => pure (some x)
          | _ => pure none
        match test, named with
        | none, _ => return (.step line [] (.write p.table p.keys (.solve (choiceOf how))),sc,none)
        | some t, some x =>
          let inner := {sc with names := (x,value .nat (.var sc.depth)) :: sc.names}
          let test ← (← g.expr inner t).bool
          return (fun rest => .step line [x] (.choose (choiceOf how) test)
              (.step line [] (.write p.table p.keys (.set (.var sc.depth))) rest),
            {sc with depth := sc.depth+1},none)
        | some _, none => throw "name the unknown with let first"
      | _, _ =>
        let (w,next,vs,_) ← source m defs sc line [] n rhs
        let [v] := vs | throw "expected one value"
        let v ← g.cast p.toShape v
        unless op == "=" || p.kind == .nat do throw s!"{op} needs numbers"
        let change : Expr → Change := match op with
          | "+=" => .add | "-=" => .sub | _ => .set
        let ss := match p.set with
          | none => v.exprs.map fun e => Step.write p.table p.keys (change e)
          | some _ => v.exprs.zipIdx.map fun (e,k) => .write p.table (p.keys ++ [.lit k]) (change e)
        return (w ∘ steps line ss,next,none)
    | .emit line name args =>
      writable
      let some shapes := g.events.lookup name | throw s!"unknown event {name}"
      return (.step line [] (.emit name (← g.arguments sc name shapes args)),sc,none)
    | .send line to amount gas during why =>
      let during ← g.opened during
      writable
      let to ← g.cast ⟨.address,none⟩ (← g.expr sc to)
      return (.step line [] (.send (← to.one) (← (← g.expr sc amount).nat) gas during (← g.reason sc why)),sc,none)
    | .perform line what =>
      if let .term (.app f _) := what then
        unless defs.any (·.name == f) do throw s!"unknown transition {f}, a transition is declared before it is used"
      else if let .term _ := what then throw "this statement has no effect"
      let (w,next,vs,_) ← source m defs sc line [] n what
      let unused := fun (what how : String) =>
        if vs.length == 1 && vs.all (·.kind == .bool) then
          s!"nobody uses {what}. Write require {how}, or let _ = {how} if it does not matter"
        else s!"nobody uses {what}. Give it a name with let, or write let _ = {how} if it does not matter"
      unless vs.isEmpty do match what with
        | .term (.app f _) => throw (unused s!"the result of {f}" s!"{f}(…)")
        | .call (.invoke t f _) .. =>
          let peer := match t with | .name x => x | _ => "…"
          throw (unused s!"the answer of {f}" s!"call {peer}.{f}(…)")
        | _ => pure ()
      return (w,{sc with depth := next.depth},none)
    | .branch line test yes no =>
      let test ← (← g.expr sc test).bool
      let (a,x,_) ← block m defs sc n yes
      let (b,y,_) ← block m defs sc n no
      let out ← match x, y with
        | some s, some t => if s == t then pure x else throw "the branches return different types"
        | some _, none => pure x
        | none, _ => pure y
      return (.branch line test a b,{sc with ended := (yes ++ no).flatMap (declared n) ++ sc.ended},out)
    | .ret .. => throw "misplaced return"

def block (m : Mode) (defs : List Transition) (sc : Scope) : Nat → List Stmt → M (Body × Returned × Nat)
  | 0, _ => throw Surface.tooMany
  | _+1, [] => return (.stop,none,sc.depth)
  | n+1, .ret line rhs :: rest => locate line do
    unless rest.isEmpty do throw "nothing can follow return"
    if let .choose .. := rhs then throw "name the chosen number with let first"
    let (w,sc,vs,_) ← source m defs sc line [] n rhs
    return (w (.ret (vs.flatMap (·.exprs))),some (vs.map (·.toShape)),sc.depth)
  | n+1, s :: rest => do
    let (w,next,out) ← locate (lineOf s) (statement m defs sc n s)
    let (b,out',depth) ← block m defs next n rest
    let out ← match out, out' with
      | some a, some b => if a == b then pure out else throw s!"line {lineOf s}: different return types"
      | some _, none => pure out
      | none, _ => pure out'
    return (w b,out,depth)
where
  lineOf : Stmt → Nat
    | .bind l .. | .gather l .. | .require l .. | .assign l .. | .emit l .. | .send l .. | .perform l ..
    | .branch l .. | .each l .. | .ret l .. => l
end

end Hence.Core.Spec.Resolve
