import Hence.Core.Spec.Meaning
import Hence.Core.Spec.Check

/-!
Every reason a method has to revert, implicit ones included. There are two lists.
`Spec.reverts` leaves out what types and earlier conditions of the same method
exclude. `Spec.remaining` also uses the invariants and that every entry fits into
one word. `Explained` and `Remaining` prove that both are complete. They are not
minimal. Running out of gas is not listed.
-/
namespace Hence.Core.Spec

inductive Cause where
  /-- Missing or malformed calldata. The strings among the arguments come with the bytes that they can have. -/
  | arguments (strings : List (String × Nat))
  | ether
  /-- A state-changing method inside a static call. -/
  | static
  /-- Another contract calls back while this one waits for an answer. The calls in
  these lines leave the method open. -/
  | reentry (lines : List Nat)
  /-- The condition is false. -/
  | require (test : Expr)
  /-- `x < y` for a difference, `y = 0` for a quotient or remainder. -/
  | undefined (op : Op) (x y : Expr)
  /-- `test` sees `vars` variables and the unknown as the next one. -/
  | unsolvable (choice : Choice) (name : String) (vars : Nat) (test : Expr)
  /-- The value is not below `limit`, so it does not fit the ABI type. -/
  | large (use abi : String) (limit : Nat) (value : Expr)
  | call (method : Signature) (target : Expr)
  /-- `gas` is the bound that code of others names for the receiver. -/
  | send (target : Expr) (gas : Option Nat)
  | create (contract : String)
  /-- The value at entry is smaller than the sum of the debits. -/
  | uncovered (table : String) (keys : List Expr) (amount : Expr)
  /-- The final value leaves the declared type. -/
  | outside (table : String) (keys : List Expr) (type : Ty)
  /-- No final value satisfies the invariants. -/
  | unbalanced (table : String) (keys : List Expr) (choice : Choice)
  deriving Repr, DecidableEq

/-- What is known about the variables: a printable form and a strict upper bound. -/
abbrev Known := List (String × Option Nat)

structure Branch where
  known : Known
  test : Expr
  taken : Bool
  deriving Repr, DecidableEq

structure Revert where
  line : Nat
  /-- The branches taken on the way, first one first. -/
  path : List Branch := []
  known : Known := []
  cause : Cause
  data : Reason := .empty
  deriving Repr

/- ## Bounds -/

def Ambient.limit : Ambient → Nat
  | .sender | .self => 2^160
  | .value | .balance | .time => 2^256

/-- A strict upper bound for the entries of a table whose keys are below the given bounds. -/
abbrev Caps := String → List (Option Nat) → Option Nat

/-- What is known about every state in which a method runs. -/
structure Limits where
  caps : Caps
  /-- Whenever the debits are covered, some value satisfies the invariants. -/
  solves : Bool := false

/-- The bounds that the declared types give. -/
def _root_.Hence.Core.Spec.declared (p : Spec) : Caps := fun t _ =>
  (p.tables.find? (·.name == t)).bind (·.value.bound)

mutual
/-- An upper bound that follows from the bounds `k` of the variables and `b` of the tables. -/
def Expr.upper (b : Caps) (k : List (Option Nat)) : Expr → Option Nat
  | .lit n => some (n+1)
  | .var i => k[i]?.join
  | .ctx a => some a.limit
  | .read t keys => b t (uppers b k keys)
  | .op o x y => match o, x.upper b k, y.upper b k with
    | .add, some a, some b => some (a + b - 1)
    | .mul, some a, some b => some ((a-1) * (b-1) + 1)
    | .sub, a, _ | .div, a, _ | .mod, a, _ => a
    | .eq, _, _ | .lt, _, _ | .le, _, _ => some 2
    | _, _, _ => none
  | .ite _ x y => match x.upper b k, y.upper b k with
    | some a, some b => some (max a b)
    | _, _ => none
def uppers (b : Caps) (k : List (Option Nat)) : List Expr → List (Option Nat)
  | [] => []
  | e :: es => e.upper b k :: uppers b k es
end

/-- The value may be at or above the limit. -/
def Expr.exceeds (b : Caps) (k : List (Option Nat)) (e : Expr) (limit : Nat) : Bool :=
  match e.upper b k with
  | none => true
  | some n => limit < n

def Wire.limit : Wire → Option Nat
  | .uint b => some (2^b) | .int b => some (2^(b-1)) | .address => some (2^160)
  | .bool | .ack => some 2 | .bytes32 => some (2^256) | .bytes n => some (2^(8*n)) | .pair => some (2^512) | .string => none

def Slot.limit (s : Slot) : Option Nat :=
  match s.wire.limit, s.ty.bound with
  | some a, some b => some (min a b)
  | a, none => a
  | none, b => b

def answers (slots : List Slot) : List (Option Nat) := (flat slots).map Slot.limit

/- ## Facts -/

/-- What follows from a condition being true or false. -/
def Expr.facts : Expr → Bool → List (Expr × Bool)
  | .ite x (.lit 0) (.lit 1), b => x.facts !b
  | .ite x y (.lit 0), true => x.facts true ++ y.facts true
  | .ite x (.lit 1) y, false => x.facts false ++ y.facts false
  | e, b => [(e,b)]

/-- `y ≤ x` follows. -/
def orders (facts : List (Expr × Bool)) (y x : Expr) : Bool :=
  facts.contains (.op .lt y x,true) || facts.contains (.op .le y x,true) ||
  facts.contains (.op .eq y x,true) || facts.contains (.op .eq x y,true) ||
  facts.contains (.op .lt x y,false) || facts.contains (.op .le x y,false)

def Expr.positive : Expr → Bool
  | .lit n => 0 < n
  | .ite _ x y => x.positive && y.positive
  | _ => false

/-- `0 < y` follows. -/
def nonzero (facts : List (Expr × Bool)) (y : Expr) : Bool :=
  y.positive || facts.contains (.op .lt (.lit 0) y,true) ||
  facts.contains (.op .eq y (.lit 0),false) || facts.contains (.op .le y (.lit 0),false)

/-- Types or facts exclude the condition. -/
def Cause.excluded (facts : List (Expr × Bool)) : Cause → Bool
  | .undefined .sub x y => y == .lit 0 || orders facts y x
  | .undefined .div _ y | .undefined .mod _ y => nonzero facts y
  | _ => false

/- ## Undefined operations -/

mutual
/-- Undefined operations inside an expression, with the branches that lead to them. -/
def Expr.partials (k : Known) : Expr → List (List Branch × Cause)
  | .lit _ | .var _ | .ctx _ => []
  | .read _ keys => partialsAll k keys
  | .op o x y =>
    x.partials k ++ y.partials k ++ match o with
      | .div | .mod | .sub => [([],.undefined o x y)]
      | _ => []
  | .ite c x y => c.partials k ++
      (x.partials k).map (fun (p,r) => (⟨k,c,true⟩ :: p,r)) ++
      (y.partials k).map (fun (p,r) => (⟨k,c,false⟩ :: p,r))
def partialsAll (k : Known) : List Expr → List (List Branch × Cause)
  | [] => []
  | e :: es => e.partials k ++ partialsAll k es
end

/-- The undefined operations of expressions that are read in one state, without
    those that are excluded or also occur on a shorter path. -/
def undefineds (k : Known) (facts : List (Expr × Bool)) (es : List Expr) : List (List Branch × Cause) :=
  let rows := (partialsAll k es).filter fun (path,c) =>
    !c.excluded (facts ++ path.flatMap fun b => b.test.facts b.taken)
  rows.eraseDups.filter fun (path,c) =>
    !rows.any fun (path',c') => c == c' && path'.length < path.length && path'.isPrefixOf path

/-- `y` is a part of the sum `x`. -/
def Expr.dominates (x y : Expr) : Bool := x == y || match x with
  | .op .add a b => a.dominates y || b.dominates y
  | _ => false

/- ## Rows -/

/-- A place in the text and what is known there. -/
structure Site where
  line : Nat
  path : List Branch := []
  known : Known := []
  facts : List (Expr × Bool) := []

namespace Site

def tops (w : Site) : List (Option Nat) := w.known.map (·.2)

def row (w : Site) (c : Cause) (data : Reason := .empty) : Revert := ⟨w.line,w.path,w.known,c,data⟩

def values (w : Site) (es : List Expr) : List Revert :=
  (undefineds w.known w.facts es).map fun (p,c) => {w with path := w.path ++ p}.row c

/-- Neither the bounds nor the facts exclude that the value reaches the limit. -/
def exceeds (w : Site) (b : Caps) (e : Expr) (limit : Nat) : Bool :=
  e.exceeds b w.tops limit && !w.facts.any fun
    | (.op .le x (.lit n),true) => n < limit && x.dominates e
    | (.op .lt x (.lit n),true) => n ≤ limit && x.dominates e
    | _ => false

def large (w : Site) (b : Caps) (use abi : String) (limit : Option Nat) (e : Expr) : List Revert :=
  match limit with
  | some n => if w.exceeds b e n then [w.row (.large use abi n e)] else []
  | none => []

def fits (w : Site) (b : Caps) (use : String) (slots : List Slot) (es : List Expr) : List Revert :=
  ((flat slots).zip es).flatMap fun (s,e) => w.large b use s.wire.abi s.limit e

/-- The keys are those of an object of the table, so its sums count the entry. -/
def placed (w : Site) (p : Spec) (b : Caps) (t : String) (keys : List Expr) : Bool :=
  p.invariants.all fun i => match i.rule.whole? with
    | some (t',tys,_) => t' != t || tys.length == keys.length && (tys.zip keys).all fun (ty,e) => ty.bound.all (!w.exceeds b e ·)
    | none => true

/-- The reasons why an update cannot be committed. -/
def update (w : Site) (p : Spec) (l : Limits) (t : String) (keys : List Expr) (change : Change) : List Revert :=
  let types := (p.tables.filter (·.name == t)).map (·.value)
  match change with
  | .set e => types.flatMap fun ty => match ty.bound with
    | some n => if w.exceeds l.caps e n then [w.row (.outside t keys ty)] else []
    | none => []
  | .add _ => (types.filter (·.bound.isSome)).map fun ty => w.row (.outside t keys ty)
  | .sub e => [w.row (.uncovered t keys e)]
  | .solve c => if l.solves && w.placed p l.caps t keys then [] else [w.row (.unbalanced t keys c)]

/-- New variables, with a name for those that have none in the source. -/
def bind (w : Site) (names : List String) (other : Nat → String) (bounds : List (Option Nat)) : Site :=
  {w with known := w.known ++ bounds.zipIdx.map fun (b,i) =>
    ((names[i]?).getD (other (w.known.length + i)),b)}

end Site

def Change.exprs : Change → List Expr
  | .set e | .add e | .sub e => [e]
  | .solve _ => []

def Event.slots (p : Spec) (event : String) : List Slot :=
  ((p.events.find? (·.name == event)).map (·.inputs.map Prod.fst)).getD []

private def number' (i : Nat) : String := s!"value {i}"

def Step.reverts (p : Spec) (l : Limits) (names : List String) (w : Site) : Step → List Revert
  | .bind e => w.values [e]
  | .choose c test => [(w.bind names number' [none]).row (.unsolvable c (names.headD "") w.tops.length test)]
  | .require test why => w.values [test] ++ [w.row (.require test) why]
  | .write t keys change => w.values (keys ++ change.exprs) ++ w.update p l t keys change
  | .emit event es => w.values es ++ w.fits l.caps s!"event {event}" (Event.slots p event) es
  | .call target sig es v _ _ why =>
    w.values (target :: es ++ [v]) ++ w.fits l.caps s!"call {sig.name}" sig.inputs es ++
      w.large l.caps "ether" "uint256" (some (2^256)) v ++ [w.row (.call sig target) why]
  | .send target v gas _ why =>
    w.values [target,v] ++ w.large l.caps "ether" "uint256" (some (2^256)) v ++ [w.row (.send target gas) why]
  | .create name slots es v why =>
    w.values (es ++ [v]) ++ w.fits l.caps s!"create {name}" slots es ++
      w.large l.caps "ether" "uint256" (some (2^256)) v ++ [w.row (.create name) why]

/-- Bounds of the new variables. -/
def Step.tops (b : Caps) (k : List (Option Nat)) : Step → List (Option Nat)
  | .bind e => [e.upper b k]
  | .choose .. => [none]
  | .call _ sig .. => answers sig.outputs
  | .create .. => [some (2^160)]
  | .require .. | .write .. | .emit .. | .send .. => []

/-- A call with an open window can change the state. -/
def Step.opens : Step → Bool
  | .call _ _ _ _ _ during _ | .send _ _ _ during _ => !during.isEmpty
  | _ => false

/-- What is known after a step. -/
def Step.after (b : Caps) (names : List String) (w : Site) (s : Step) : Site :=
  let facts := match s with
    | .require test _ => w.facts ++ test.facts true
    | s => if s.opens then [] else w.facts
  let other := match s with
    | .call _ sig .. => fun _ => s!"{sig.name}(…)"
    | _ => number'
  {w with facts}.bind names other (s.tops b w.tops)

/-- The larger of two lists of bounds. -/
def join : Option (List (Option Nat)) → Option (List (Option Nat)) → Option (List (Option Nat))
  | none, x | x, none => x
  | some xs, some ys => some (xs.zipWith (fun | some a, some b => some (max a b) | _, _ => none) ys)

/-- Bounds of the returned values. `none` if nothing is returned. -/
def Body.bounds (b : Caps) : Body → List (Option Nat) → Option (List (Option Nat))
  | .stop, _ => none
  | .ret es, k => some (es.map (·.upper b k))
  | .step _ _ s rest, k => rest.bounds b (k ++ s.tops b k)
  | .branch _ _ yes no rest, k => join (yes.bounds b k) (join (no.bounds b k) (rest.bounds b k))
  | .inline _ _ _ args body rest, k =>
    rest.bounds b (k ++ (body.bounds b (args.map (·.upper b k))).getD [])

/-- A call inside may change the state. -/
def Body.opens : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => s.opens || rest.opens
  | .branch _ _ yes no rest => yes.opens || no.opens || rest.opens
  | .inline _ _ _ _ body rest => body.opens || rest.opens

/-- `outputs` belong to the method and are absent inside a transition. -/
def Body.reverts (p : Spec) (l : Limits) (outputs : Option (List Slot)) (see : Known → Expr → String) :
    Body → Site → List Revert
  | .stop, _ => []
  | .ret es, w => w.values es ++ (outputs.map fun slots => w.fits l.caps "result" slots es).getD []
  | .step line names s rest, w =>
    let w := {w with line}
    s.reverts p l names w ++ rest.reverts p l outputs see (s.after l.caps names w)
  | .branch line test yes no rest, w =>
    let w := {w with line}
    let side (yes : Bool) := {w with
      path := w.path ++ [⟨w.known,test,yes⟩], facts := w.facts ++ test.facts yes}
    w.values [test] ++ yes.reverts p l outputs see (side true) ++ no.reverts p l outputs see (side false) ++
      rest.reverts p l outputs see {w with facts := if yes.opens || no.opens then [] else w.facts}
  | .inline line _ names args body rest, w =>
    let w := {w with line}
    -- Inside a transition its parameters read as the arguments of this use.
    let inner := {w with known := args.map fun e => (see w.known e,e.upper l.caps w.tops), facts := []}
    w.values args ++ body.reverts p l none see inner ++
      rest.reverts p l outputs see ({w with facts := if body.opens then [] else w.facts}.bind names number'
        ((body.bounds l.caps inner.tops).getD []))

def Body.calls : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => (match s with | .call .. | .send .. | .create .. => true | _ => false) || rest.calls
  | .branch _ _ a b rest => a.calls || b.calls || rest.calls
  | .inline _ _ _ _ a rest => a.calls || rest.calls

/- ## Printing -/

private def Expr.isCondition (p : Spec) (k : Known) : Expr → Bool
  | .op .eq .. | .op .lt .. | .op .le .. => true
  | .read t _ => (p.tables.find? (·.name == t)).any (·.value == .bool)
  -- A name below 2 is a `bool`, or a member of two, whose number reads the same.
  | .var i => k[i]?.any (·.2 == some 2)
  | .ite _ (.lit 0) (.lit 1) => true
  | .ite _ (.lit 1) y => y.isCondition p k
  | .ite _ x (.lit 0) => x.isCondition p k
  | .ite _ x y => x.isCondition p k && y.isCondition p k
  | _ => false

private def paren (outer inner : Nat) (s : String) : String := if inner < outer then s!"({s})" else s

/-- Powers and differences keep their strength, see `Surface.strength`. -/
private def number (level n : Nat) : String :=
  let ten := n.log2 * 1233 / 4096
  let ten := if 10^ten < n then ten+1 else ten
  if n ≥ 10^6 && 10^ten == n then paren level 6 s!"10^{ten}"
  else if n ≥ 2^64 && 2^n.log2 == n then paren level 6 s!"2^{n.log2}"
  else if n ≥ 2^64 && 2^(n+1).log2 == n+1 then paren level 4 s!"2^{(n+1).log2} - 1"
  -- Just below the end of the words or of the addresses. No hash and no address of somebody is there.
  else if n < 2^256 && 2^256 - n < 2^160 then paren level 4 s!"2^256 - {2^256 - n}"
  else if n < 2^160 && 2^160 - n < 2^80 then paren level 4 s!"2^160 - {2^160 - n}"
  -- Most likely an address.
  else if n.log2 / 10 == 15 then s!"0x{String.ofList ((Nat.toDigits 16 (2^160 + n)).drop 1)}"
  -- Most likely a hash, such as the name of a role.
  else if n.log2 / 16 == 15 then s!"0x{String.ofList ((Nat.toDigits 16 (2^256 + n)).drop 1)}"
  else toString n

/-- A text of the source in its quotes. Any other number stays a number. -/
private def quoted (n : Nat) : Option String := do
  let rec bytes : Nat → Nat → List Nat → Option (List Nat)
    | _, 0, out => some out
    | 0, _, _ => none
    | fuel+1, n, out => bytes fuel ((n-1)/256) ((n-1)%256 :: out)
  let bs ← bytes (n.log2/8+1) n []
  guard (bs.all fun b => 32 ≤ b && b ≤ 126)
  return s!"\"{String.ofList (bs.map Char.ofNat)}\""

/-- Whether an expression is a text. The strict upper bound of a variable tells it: that of a text with at most `n` bytes
is `(256^(n+1) - 1) / 255`. A finite type with 257 members would have the same one as `String[1]`, so that stays a number. -/
private def Expr.isText (p : Spec) (k : Known) : Expr → Bool
  | .read t _ => (p.tables.find? (·.name == t)).any fun t => (t.value matches .text _)
  | .var i => match k[i]? with
    | some (_,some b) => 257 < b && b*255+1 == 2^(8*(b.log2/8+1))
    | _ => false
  | .ite _ x y => x.isText p k || y.isText p k
  | _ => false

mutual
/-- `text`: the value is a text. A literal does not show it, so the place where it stands has to. -/
private def Expr.write (p : Spec) (k : Known) (text : Bool) (level : Nat) : Expr → String
  | .lit n => (if text then quoted n else none).getD (number level n)
  | .var i => match k[i]? with
    -- The parameter of a transition can stand for a literal.
    | some (x,_) => (if text then x.toNat?.bind quoted else none).getD (paren level (if x.contains ' ' then 0 else 9) x)
    | none => s!"?{i}"
  | .ctx a => match a with
    | .sender => "caller" | .self => "self" | .value => "paid"
    | .balance => "self.balance" | .time => "now"
  | .read t keys =>
    let table := p.tables.find? (·.name == t)
    let args := writeAll p k ((table.map (·.keys)).getD []) keys
    match table, t.splitOn "." with
    | _, [e,f] => s!"{e}({String.intercalate ", " args}).{f}"
    | some {keys := [.index _], ..}, _ => s!"{t}[{String.intercalate ", " args}]"
    | _, _ => if args.isEmpty then t else s!"{t}({String.intercalate ", " args})"
  | .op o x y =>
    let (s,n) := match o with
      | .eq => ("==",3) | .lt => ("<",3) | .le => ("<=",3) | .add => ("+",4) | .sub => ("-",4)
      | .mul => ("*",5) | .div => ("/",5) | .mod => ("%",5) | .pow => ("^",6)
    let text := o == .eq && (x.isText p k || y.isText p k)
    -- Only sums and products chain to the left.
    paren level n s!"{x.write p k text (if n == 4 || n == 5 then n else n+1)} {s} {y.write p k text (n+1)}"
  | .ite (.op .eq x y) (.lit 0) (.lit 1) =>
    let text := x.isText p k || y.isText p k
    paren level 3 s!"{x.write p k text 4} != {y.write p k text 4}"
  | .ite c (.lit 0) (.lit 1) => s!"!{c.write p k false 9}"
  | .ite c x y =>
    if x.isCondition p k && y == .lit 0 then paren level 2 s!"{c.write p k false 2} && {x.write p k false 3}"
    else if x == .lit 1 && y.isCondition p k then paren level 1 s!"{c.write p k false 1} || {y.write p k false 2}"
    else paren level 0 s!"if {c.write p k false 1} then {x.write p k text 1} else {y.write p k text 1}"
/-- The types say which of the expressions are texts. -/
private def writeAll (p : Spec) (k : Known) (types : List Ty) : List Expr → List String
  | [] => []
  | e :: es => e.write p k (types.head?.any (· matches .text _)) 1 :: writeAll p k types.tail es
end

def Expr.print (p : Spec) (k : Known) (level : Nat) (e : Expr) : String := e.write p k false level

private def Expr.negation : Expr → Expr
  | .op .lt x y => .op .le y x
  | .op .le x y => .op .lt y x
  | .ite x (.lit 0) (.lit 1) => x
  | x => .not x

def Cause.kind : Cause → String
  | .arguments _ | .ether => "abi"
  | .static => "static-write"
  | .reentry _ => "reentry"
  | .require _ => "require"
  | .undefined .. => "undefined"
  | .unsolvable .. | .unbalanced .. => "no-solution"
  | .large .. | .outside .. => "result-width"
  | .call .. | .send .. | .create _ => "external-call"
  | .uncovered .. => "debit"

def Cause.isArguments : Cause → Bool
  | .arguments _ => true
  | _ => false

/-- It needs a contract that exists already. -/
def Cause.later : Cause → Bool
  | .static | .reentry _ => true
  | _ => false

/-- When the call reverts, as a sentence without a full stop. `at_` names a line of the source. -/
def Revert.condition (p : Spec) (r : Revert) (at_ : Nat → String := fun n => s!"line {n}") : String :=
  let e := Expr.print p r.known 1
  let place (t : String) (keys : List Expr) := e (.read t keys)
  let text := match r.cause with
    | .arguments strings => "the calldata does not match the signature" ++ if strings.isEmpty then "" else
        String.join (strings.map fun (x,n) => s!", {if x.isEmpty then "a string" else x} is longer than {n} bytes") ++
          ", or a string reaches behind the end of the calldata"
    | .ether => "ether is sent"
    | .static => "it runs inside a static call and has an effect"
    | .reentry lines => "another contract calls it while a call of this contract is running" ++ match lines with
      | [] => ""
      | [n] => s!", unless the latest such call is the one in {at_ n}"
      | ns => s!", unless the latest such call is one of those in {String.intercalate " or in " (ns.map at_)}"
    | .require (.lit 0) => "always"
    | .require t => e t.negation
    | .undefined .sub x y => s!"{e x} < {e y}, so the difference is undefined"
    | .undefined _ _ y => s!"{e y} == 0, so the quotient is undefined"
    | .unsolvable c x _ t => s!"no {match c with | .only => "" | .least => "least " | .greatest => "greatest "}{x} satisfies {e t}"
    | .large use abi _ v => s!"{e v} does not fit {abi} in {use}"
    | .call m target => s!"{e target}.{m.name} fails or returns malformed data"
    | .send target gas => s!"{e target} does not accept the ether{(gas.map fun n => s!" with {n} gas").getD ""}, or there is too little of it"
    | .create c => s!"{c} cannot be created"
    | .uncovered t keys v => s!"{place t keys} at entry does not cover all debits, here {e v}"
    | .outside t keys ty => s!"the new {place t keys} is not below {(ty.bound.map (number 0)).getD "its limit"}"
    | .unbalanced t keys _ => s!"no value of {place t keys} satisfies the invariants"
  let path := r.path.map fun b => (if b.taken then b.test else b.test.negation).print p b.known 1
  let data := match r.data with
    | .empty => ""
    | .invalid => " [INVALID, takes all gas]"
    | .text m => s!" [\"{m}\"]"
    | .passed => " [its reason]"
    | .error x es =>
      let types := ((p.errors.find? (·.name == x)).map (·.inputs.map (·.ty))).getD []
      s!" [{x}({String.intercalate ", " (writeAll p r.known types es)})]"
  text ++ (if path.isEmpty then "" else s!" when {String.intercalate " and " path}") ++ data

/-- `place` names a line of the source. -/
def Revert.print (p : Spec) (place : Nat → String) (r : Revert) : String :=
  (if r.line == 0 then "" else place r.line ++ ": ") ++ r.condition p place

/-- What is known when a method begins. -/
def Method.site (m : Method) : Site :=
  let names := m.inputs.flatMap fun s => match s.count with
    | none => [s.name]
    | some n => (List.range n).map fun i => s!"{s.name}[{i}]"
  Site.bind {line := m.line} names number' (answers m.inputs)

/-- The lines with calls that leave the method open. -/
def Body.leaves (name : String) : Body → List Nat
  | .stop | .ret _ => []
  | .step n _ (.call _ _ _ _ _ during _) rest | .step n _ (.send _ _ _ during _) rest => (if during.contains name then [n] else []) ++ rest.leaves name
  | .step _ _ _ rest => rest.leaves name
  | .branch _ _ yes no rest => yes.leaves name ++ no.leaves name ++ rest.leaves name
  | .inline _ _ _ _ body rest => body.leaves name ++ rest.leaves name

/-- The strings among the arguments, with the greatest length in bytes. -/
def Method.strings (m : Method) : List (String × Nat) :=
  m.inputs.filterMap fun s => match s.ty with | .text n => some (s.name,n) | _ => none

/-- All revert conditions of one method, except those that `l` excludes. The first
    ones do not depend on its body. -/
def Method.rows (p : Spec) (l : Limits) (m : Method) : List Revert :=
  let entries := p.methods ++ p.receive.toList
  let guarded := entries.any (·.body.calls)
  [⟨0,[],[],.arguments m.strings,.empty⟩] ++
  (if m.payable then [] else [⟨0,[],[],.ether,.empty⟩]) ++
  (if m.view then [] else [⟨0,[],[],.static,.empty⟩]) ++
  (if guarded then [⟨0,[],[],.reentry (entries.flatMap (·.body.leaves m.name)).eraseDups,.empty⟩] else []) ++
  m.body.reverts p l (some m.outputs) (fun k e => e.print p k 1) m.site

/-- The conditions that the declared types do not exclude. -/
def Method.reverts (p : Spec) (m : Method) : List Revert := m.rows p ⟨p.declared,false⟩

/- ## Bounds of a real state

A contract stores every number in one word, and its invariants hold whenever
somebody calls it. Both exclude conditions that the types allow. -/

/-- The entries of a table are below `limit` for all keys in the box, where every
    key has its own range. Without a box this holds for all keys. -/
structure Cap where
  table : String
  box : Option (List (Nat × Option Nat))
  limit : Nat
  deriving Repr

/-- `e ≤ n` bounds every entry in these sums and multiples. -/
def Expr.parts : Expr → Nat → List (String × List Expr × Nat)
  | .read t ks, n => [(t,ks,n)]
  | .op .add x y, n => x.parts n ++ y.parts n
  | .op .mul x (.lit k), n | .op .mul (.lit k) x, n => if k = 0 then [] else x.parts (n / k)
  | _, _ => []

/-- What a condition says about single entries. `box` finds the range of the keys. -/
def Expr.caps (box : List Expr → Option (List (Nat × Option Nat))) (e : Expr) : List Cap :=
  (e.facts true).flatMap fun
    | (.op .le x (.lit n),true) => rows (x.parts n)
    | (.op .lt x (.lit (n+1)),true) => rows (x.parts n)
    | _ => []
where rows (xs : List (String × List Expr × Nat)) : List Cap :=
  xs.filterMap fun (t,ks,n) => (box ks).map fun b => ⟨t,some b,n+1⟩

/-- Written keys, one entry. -/
def single : List Expr → Option (List (Nat × Option Nat))
  | [] => some []
  | .lit k :: ks => (single ks).map ((k,some (k+1)) :: ·)
  | _ => none

/-- The keys of `each x: E`, all entries. -/
def whole (tys : List Ty) (ks : List Expr) : Option (List (Nat × Option Nat)) :=
  if ks == (List.range tys.length).map .var then some (tys.map fun t => (0,t.bound)) else none

def Cap.contains (c : Cap) (ks : List Nat) : Bool :=
  c.box.all fun box => box.length == ks.length && (box.zip ks).all fun ((lo,hi),k) => lo ≤ k && hi.all (k < ·)

def Cap.covers (c : Cap) (us : List (Option Nat)) : Bool :=
  c.box.all fun box => box.length == us.length && (box.zip us).all fun ((lo,hi),u) =>
    lo == 0 && hi.all fun h => u.any (· ≤ h)

def least : List Nat → Option Nat
  | [] => none
  | n :: ns => some (match least ns with | some m => min n m | none => n)

/-- All keys below the bounds, if there are only a few. -/
def tuples : List (Option Nat) → Option (List (List Nat))
  | [] => some [[]]
  | none :: _ => none
  | some u :: us => do
    let rest ← tuples us
    if u * rest.length > 64 then none
    else some ((List.range u).flatMap fun k => rest.map (k :: ·))

def Caps.of (cs : List Cap) : Caps := fun t us =>
  let mine := cs.filter (·.table == t)
  match least ((mine.filter (·.covers us)).map (·.limit)) with
  | some n => some n
  | none => do
    let ns ← (← tuples us).mapM fun ks => least ((mine.filter (·.contains ks)).map (·.limit))
    return ns.foldl max 0

def Caps.min (a b : Caps) : Caps := fun t us => match a t us, b t us with
  | some n, some m => some (Nat.min n m)
  | none, x | x, none => x

/-- One word holds an entry whose keys have the declared types. -/
def Caps.words (p : Spec) : Caps :=
  p.declared.min (.of (p.tables.map fun t => ⟨t.name,some (t.keys.map fun ty => (0,ty.bound)),2^256⟩))

/-- Bounds that follow from single conditions. -/
def Rule.caps : Rule → List Cap
  | .holds e => e.caps single
  | .every tys e => e.caps (Spec.whole tys)
  | _ => []

/-- The entry of an object is not larger than the sum over all. -/
def Rule.sums (b : Caps) (r : Rule) : List Cap := match r.whole? with
  | some (t,tys,total) => (total.upper b []).toList.map fun n => ⟨t,some (tys.map fun ty => (0,ty.bound)),n⟩
  | none => []

mutual
def Expr.reads (t : String) : Expr → Bool
  | .lit _ | .var _ | .ctx _ => false
  | .read t' keys => t' == t || readsAny t keys
  | .op _ x y => x.reads t || y.reads t
  | .ite x y z => x.reads t || y.reads t || z.reads t
def readsAny (t : String) : List Expr → Bool
  | [] => false
  | e :: es => e.reads t || readsAny t es
end

/- An expression has the same value in two states with the same tables, as far as it reads them. -/
mutual
theorem reads_eval {s t : State} (c : Ctx) (env : List Nat) : ∀ (e : Expr), (∀ T, e.reads T = true → s T = t T) →
    e.eval s c env = e.eval t c env
  | .lit _, _ | .var _, _ | .ctx _, _ => rfl
  | .read T keys, h => by
    simp only [Expr.reads,Bool.or_eq_true] at h
    rw [Expr.eval,Expr.eval,readsAny_eval c env keys fun T' h' => h T' (.inr h'),h T (.inl (by simp))]
  | .op _ x y, h => by
    simp only [Expr.reads,Bool.or_eq_true] at h
    rw [Expr.eval,Expr.eval,reads_eval c env x fun T h' => h T (.inl h'),reads_eval c env y fun T h' => h T (.inr h')]
  | .ite x y z, h => by
    simp only [Expr.reads,Bool.or_eq_true] at h
    rw [Expr.eval,Expr.eval,reads_eval c env x fun T h' => h T (.inl (.inl h')),
      reads_eval c env y fun T h' => h T (.inl (.inr h')),reads_eval c env z fun T h' => h T (.inr h')]
theorem readsAny_eval {s t : State} (c : Ctx) (env : List Nat) : ∀ (es : List Expr), (∀ T, readsAny T es = true → s T = t T) →
    evalAll s c env es = evalAll t c env es
  | [], _ => rfl
  | e :: es, h => by
    simp only [readsAny,Bool.or_eq_true] at h
    rw [evalAll,evalAll,reads_eval c env e fun T h' => h T (.inl h'),readsAny_eval c env es fun T h' => h T (.inr h')]
end

/-- The rule depends on single entries of the table. -/
def Rule.reads (t : String) : Rule → Bool
  | .holds e | .every _ e => e.reads t
  | r@(.sum _ _ part total) => total.reads t || r.whole?.isNone && part.reads t
  | .grows x y => x.reads t || y.reads t

/-- The rule is the sum over all entries of the table. -/
def Rule.sums? (t : String) (r : Rule) : Bool := r.whole?.any (·.1 == t)

private theorem vars_read {t : String} (n : Nat) : readsAny t (vars n) = false := by
  unfold vars
  induction List.range n with
  | nil => rfl
  | cons _ _ ih => simpa [readsAny,Expr.reads] using ih

/-- A sum has the same value in all states that agree on the tables other than `t`. -/
theorem Rule.sum_unread {t : String} {outer tys : List Ty} {part total : Expr} (reads : (sum outer tys part total).reads t = false)
    (sums : (sum outer tys part total).sums? t = false) : part.reads t = false ∧ total.reads t = false := by
  cases e : (sum outer tys part total).whole? with
  | none => simp only [Rule.reads,e,Option.isNone_none,Bool.true_and,Bool.or_eq_false_iff] at reads; exact reads.symm
  | some row =>
    obtain ⟨t',tys',total'⟩ := row
    simp only [Rule.reads,Bool.or_eq_false_iff] at reads
    refine ⟨?_,reads.1⟩
    simp only [sums?,e,Option.any_some] at sums
    have eq := whole?_eq e
    simp only [whole,sum.injEq] at eq
    rw [eq.2.2.1,Expr.reads,sums,vars_read]; rfl

/-- If the rule is a sum over the table, it is over objects of these types. -/
def Rule.counts (t : String) (tys : List Ty) (r : Rule) : Bool := r.whole?.all fun (t',tys',_) => t' != t || tys' == tys

/-- After this update and one open value in `t`, the invariants still have a
    solution: only the sum over `t` sees the change, and it can only have become smaller. -/
def restores (p : Spec) (t table : String) (d : Delta) : Bool :=
  let summed := p.invariants.any (·.rule.sums? table)
  !p.invariants.any (·.rule.reads table) && match d with
    | .sub _ => table == t || !summed
    | .solve _ => table == t
    | .set _ | .add _ => !summed && (p.tables.filter (·.name == table)).all (·.value.bound.isNone)

def Delta.kind : Delta → Delta
  | .set _ => .set 0
  | .add _ => .add 0
  | .sub _ => .sub 0
  | .solve c => .solve c

def Change.kind : Change → Delta
  | .set _ => .set 0
  | .add _ => .add 0
  | .sub _ => .sub 0
  | .solve c => .solve c

def Step.writes : Step → List (String × Delta)
  | .write t _ change => [(t,change.kind)]
  | _ => []

def Body.writes : Body → List (String × Delta)
  | .stop | .ret _ => []
  | .step _ _ s rest => s.writes ++ rest.writes
  | .branch _ _ yes no rest => yes.writes ++ no.writes ++ rest.writes
  | .inline _ _ _ _ body rest => body.writes ++ rest.writes

/-- The table whose open values always have a solution. -/
def Body.balances (p : Spec) (b : Caps) (body : Body) : Option String := do
  let t ← body.writes.findSome? fun | (t,.solve _) => some t | _ => none
  let fits := p.invariants.any fun i => match i.rule.whole? with
    | some (t',tys,total) => t' == t && p.invariants.all (·.rule.counts t tys) && (p.tables.filter (·.name == t)).all fun r => r.value.bound.all (!total.exceeds b [] ·)
    | none => false
  let still := p.invariants.all fun i => match i.rule with | .grows .. => false | _ => true
  if fits && still && body.writes.all (fun (t',d) => restores p t t' d) then some t else none

/-- The bounds in every state between two calls. -/
def Caps.stored (p : Spec) : Caps :=
  let first := (Caps.words p).min (.of (p.invariants.flatMap (·.rule.caps)))
  first.min (.of (p.invariants.flatMap (·.rule.sums first)))

def Limits.stored (p : Spec) (m : Method) : Limits :=
  ⟨.stored p,(m.body.balances p (.stored p)).isSome⟩

end Spec

/-- The constructor, every method and `receive()`, in this order. -/
def Spec.table (p : Spec) (first later : Spec.Method → Spec.Limits) : List (String × List Spec.Revert) :=
  -- Nobody can call a contract statically or a second time before it exists.
  ("constructor",(p.creation.rows p (first p.creation)).filter fun r => !r.cause.later) ::
    p.methods.map (fun m => (m.canonical,m.rows p (later m))) ++
    -- Empty calldata always matches.
    (p.receive.toList.map fun m => ("receive()",(m.rows p (later m)).filter (!·.cause.isArguments)))

/-- Every condition that the declared types allow. -/
def Spec.reverts (p : Spec) : List (String × List Spec.Revert) :=
  p.table (fun _ => ⟨p.declared,false⟩) fun _ => ⟨p.declared,false⟩

/-- The conditions that remain for a contract whose states are valid and stored in words. -/
def Spec.remaining (p : Spec) : List (String × List Spec.Revert) :=
  p.table (fun _ => ⟨.words p,false⟩) (.stored p)

def Spec.explain (p : Spec) (place : Nat → String := fun n => s!"line {n}") : List String :=
  p.remaining.flatMap fun (title,rs) => s!"{title} reverts if" :: (rs.map ("  " ++ ·.print p place)).eraseDups

end Hence.Core
