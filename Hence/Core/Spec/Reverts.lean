import Hence.Core.Spec.Meaning

/-!
Every reason a method has to revert, implicit ones included. The list is
complete and not minimal: it follows the text of the specification and does not
prove that a listed condition can never occur. Running out of gas is not listed.
-/
namespace Hence.Core.Spec

inductive Cause where
  /-- Missing or malformed calldata. -/
  | arguments
  | ether
  /-- A state-changing method inside a static call. -/
  | static
  /-- Another contract calls back while this one waits for an answer. -/
  | reentry
  /-- The condition is false. -/
  | require (test : Expr)
  /-- `x < y` for a difference, `y = 0` for a quotient or remainder. -/
  | undefined (op : Op) (x y : Expr)
  | unsolvable (choice : Choice) (name : String) (test : Expr)
  /-- The value does not fit the ABI type. -/
  | large (use : String) (abi : String) (value : Expr)
  | call (method : String) (target : Expr)
  | send (target : Expr)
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

/-- An upper bound that follows from the types alone. -/
def Expr.upper (p : Spec) (k : Known) : Expr → Option Nat
  | .lit n => some (n+1)
  | .var i => (k[i]?).bind (·.2)
  | .ctx a => some (match a with | .sender | .self => 2^160 | _ => 2^256)
  | .read t _ => (p.tables.find? (·.name == t)).bind (·.value.bound)
  | .op o x y => match o with
    | .add => do return (← x.upper p k) + (← y.upper p k)
    | .mul => do return (← x.upper p k) * (← y.upper p k)
    | .sub | .div | .mod => x.upper p k
    | .eq | .lt | .le => some 2
    | .pow => none
  | .ite _ x y => do return max (← x.upper p k) (← y.upper p k)

private def exceeds (p : Spec) (k : Known) (e : Expr) (limit : Option Nat) : Bool :=
  match limit, e.upper p k with
  | none, _ => false
  | some _, none => true
  | some a, some b => a < b

private def Expr.positive : Expr → Bool
  | .lit n => 0 < n
  | .ite _ x y => x.positive && y.positive
  | _ => false

private def Expr.isCondition : Expr → Bool
  | .op .eq .. | .op .lt .. | .op .le .. => true
  | .ite _ (.lit 0) (.lit 1) => true
  | .ite _ (.lit 1) y => y.isCondition
  | .ite _ x (.lit 0) => x.isCondition
  | _ => false

private def Wire.limit : Wire → Option Nat
  | .uint b => some (2^b) | .int b => some (2^(b-1)) | .address => some (2^160)
  | .bool | .ack => some 2 | .bytes32 => some (2^256) | .pair => some (2^512) | .string => none

mutual
/-- Undefined operations inside an expression, with the branches that lead to them. -/
def Expr.partials (k : Known) : Expr → List (List Branch × Cause)
  | .lit _ | .var _ | .ctx _ => []
  | .read _ keys => partialsAll k keys
  | .op o x y =>
    x.partials k ++ y.partials k ++ match o with
      | .div | .mod => if y.positive then [] else [([],.undefined o x y)]
      | .sub => if y == .lit 0 then [] else [([],.undefined o x y)]
      | _ => []
  | .ite c x y => c.partials k ++
      (x.partials k).map (fun (p,r) => (⟨k,c,true⟩ :: p,r)) ++
      (y.partials k).map (fun (p,r) => (⟨k,c,false⟩ :: p,r))
def partialsAll (k : Known) : List Expr → List (List Branch × Cause)
  | [] => []
  | e :: es => e.partials k ++ partialsAll k es
end

/-- `y ≤ x` follows from this branch. -/
private def Branch.orders (b : Branch) (y x : Expr) : Bool :=
  if b.taken then b.test == .op .lt y x || b.test == .op .le y x
  else b.test == .op .lt x y || b.test == .op .le x y

/-- Undefined operations of expressions that are read in one state. A row goes
    away if its own path excludes it, or if it also occurs on a shorter path. -/
private def undefineds (k : Known) (es : List Expr) : List (List Branch × Cause) :=
  let rows := (partialsAll k es).filter fun (path,c) => match c with
    | .undefined .sub x y => !path.any (·.orders y x)
    | _ => true
  rows.eraseDups.filter fun (path,c) =>
    !rows.any fun (path',c') => c == c' && path'.length < path.length && path'.isPrefixOf path

private structure Place' where
  line : Nat
  path : List Branch
  known : Known

private def Place'.at (w : Place') (c : Cause) (data : Reason := .empty) : Revert :=
  ⟨w.line,w.path,w.known,c,data⟩

private def Place'.values (w : Place') (es : List Expr) : List Revert :=
  (undefineds w.known es).map fun (p,c) => {w with path := w.path ++ p}.at c

private def Place'.fits (w : Place') (p : Spec) (use : String) (slots : List Slot) (es : List Expr) : List Revert :=
  ((flat slots).zip es).filterMap fun (s,e) =>
    if exceeds p w.known e s.wire.limit || exceeds p w.known e s.ty.bound then
      some (w.at (.large use s.wire.abi e)) else none

private def answers (slots : List Slot) : List (Option Nat) := (flat slots).map fun s =>
  match s.wire.limit, s.ty.bound with
  | some a, some b => some (min a b)
  | a, none => a
  | none, b => b

private def Step.reverts (p : Spec) (w : Place') : Step → List Revert
  | .bind e => w.values [e]
  | .choose c test => [w.at (.unsolvable c "" test)]
  | .require test why => w.values [test] ++ [w.at (.require test) why]
  | .write t keys change =>
    let ty := ((p.tables.find? (·.name == t)).map (·.value)).getD .uint
    let outside e := if exceeds p w.known e ty.bound then [w.at (.outside t keys ty)] else []
    w.values keys ++ match change with
      | .set e => w.values [e] ++ outside e
      | .add e => w.values [e] ++ (if ty.bound.isSome then [w.at (.outside t keys ty)] else [])
      | .sub e => w.values [e] ++ [w.at (.uncovered t keys e)]
      | .solve c => [w.at (.unbalanced t keys c)]
  | .emit event es =>
    let slots := ((p.events.find? (·.name == event)).map (·.inputs.map Prod.fst)).getD []
    w.values es ++ w.fits p s!"event {event}" slots es
  | .call target sig es v _ _ =>
    w.values (target :: es ++ [v]) ++ w.fits p s!"call {sig.name}" sig.inputs es ++
      (if exceeds p w.known v (some (2^256)) then [w.at (.large "ether" "uint256" v)] else []) ++
      [w.at (.call sig.name target)]
  | .send target v => w.values [target,v] ++
      (if exceeds p w.known v (some (2^256)) then [w.at (.large "ether" "uint256" v)] else []) ++
      [w.at (.send target)]
  | .create name slots es v => w.values (es ++ [v]) ++ w.fits p s!"create {name}" slots es ++ [w.at (.create name)]

/-- Bounds of the new variables. -/
private def Step.answers (p : Spec) (k : Known) : Step → List (Option Nat)
  | .bind e => [e.upper p k]
  | .choose .. => [none]
  | .call _ sig .. => Spec.answers sig.outputs
  | .create .. => [some (2^160)]
  | _ => []

private def extend (k : Known) (names : List String) (bounds : List (Option Nat)) (other := "value") : Known :=
  k ++ bounds.zipIdx.map fun (b,i) => ((names[i]?).getD s!"{other} {k.length + i}",b)

/-- Also returns the bounds of the returned values. -/
private def Body.reverts (p : Spec) (outputs : Option (List Slot)) (show' : Known → Expr → String) :
    Body → Place' → List Revert × List (Option Nat)
  | .stop, _ => ([],[])
  | .ret es, w =>
    (w.values es ++ (outputs.map fun slots => w.fits p "result" slots es).getD [],es.map (·.upper p w.known))
  | .step line names s rest, w =>
    let w := {w with line}
    let own := (s.reverts p w).map fun r => match r.cause with
      | .unsolvable c _ t => {r with
          cause := .unsolvable c (names.headD "") t, known := extend r.known names [none]}
      | _ => r
    let known := match s, names with
      | .call _ sig .., [] => w.known ++ (s.answers p w.known).map (s!"{sig.name}(…)",·)
      | _, _ => extend w.known names (s.answers p w.known)
    let (more,out) := rest.reverts p outputs show' {w with known}
    (own ++ more,out)
  | .branch line test yes no rest, w =>
    let w := {w with line}
    let side (b : Bool) := {w with path := w.path ++ [⟨w.known,test,b⟩]}
    let (a,x) := yes.reverts p outputs show' (side true)
    let (b,y) := no.reverts p outputs show' (side false)
    let (more,z) := rest.reverts p outputs show' w
    (w.values [test] ++ a ++ b ++ more,if x.isEmpty then if y.isEmpty then z else y else x)
  | .inline line _ names args body rest, w =>
    let w := {w with line}
    -- Inside a transition its parameters read as the arguments of this use.
    let inner := args.map fun e => (show' w.known e,e.upper p w.known)
    let (own,out) := body.reverts p none show' {w with known := inner}
    let (more,z) := rest.reverts p outputs show' {w with known := extend w.known names out}
    (w.values args ++ own ++ more,z)

private def Body.calls : Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => (match s with | .call .. | .send .. | .create .. => true | _ => false) || rest.calls
  | .branch _ _ a b rest => a.calls || b.calls || rest.calls
  | .inline _ _ _ _ a rest => a.calls || rest.calls

/- ## Printing -/

private def number (n : Nat) : String :=
  let ten := n.log2 * 1233 / 4096
  let ten := if 10^ten < n then ten+1 else ten
  if n ≥ 10^6 && 10^ten == n then s!"10^{ten}"
  else if n ≥ 2^64 && 2^n.log2 == n then s!"2^{n.log2}"
  else if n ≥ 2^64 && 2^(n+1).log2 == n+1 then s!"2^{(n+1).log2} - 1"
  else toString n

private def paren (outer inner : Nat) (s : String) : String := if inner < outer then s!"({s})" else s

mutual
def Expr.print (p : Spec) (k : Known) (level : Nat) : Expr → String
  | .lit n => number n
  | .var i => match k[i]? with | some (x,_) => paren level (if x.contains ' ' then 0 else 9) x | none => s!"?{i}"
  | .ctx a => match a with
    | .sender => "msg.sender" | .self => "self" | .value => "msg.value"
    | .balance => "self.balance" | .time => "block.timestamp"
  | .read t keys =>
    let args := printAll p k keys
    match (p.tables.find? (·.name == t)), t.splitOn "." with
    | _, [e,f] => s!"{e}({String.intercalate ", " args}).{f}"
    | some {keys := [.index _], ..}, _ => s!"{t}[{String.intercalate ", " args}]"
    | _, _ => if args.isEmpty then t else s!"{t}({String.intercalate ", " args})"
  | .op o x y =>
    let (s,n) := match o with
      | .eq => ("==",3) | .lt => ("<",3) | .le => ("<=",3) | .add => ("+",4) | .sub => ("-",4)
      | .mul => ("*",5) | .div => ("/",5) | .mod => ("%",5) | .pow => ("^",6)
    paren level n s!"{x.print p k n} {s} {y.print p k (n+1)}"
  | .ite (.op .eq x y) (.lit 0) (.lit 1) => paren level 3 s!"{x.print p k 4} != {y.print p k 4}"
  | .ite c (.lit 0) (.lit 1) => s!"!{c.print p k 9}"
  | .ite c x y =>
    if x.isCondition && y == .lit 0 then paren level 2 s!"{c.print p k 2} && {x.print p k 3}"
    else if x == .lit 1 && y.isCondition then paren level 1 s!"{c.print p k 1} || {y.print p k 2}"
    else paren level 0 s!"if {c.print p k 1} then {x.print p k 1} else {y.print p k 1}"
def printAll (p : Spec) (k : Known) : List Expr → List String
  | [] => []
  | e :: es => e.print p k 1 :: printAll p k es
end

private def Expr.negation : Expr → Expr
  | .op .lt x y => .op .le y x
  | .op .le x y => .op .lt y x
  | .ite x (.lit 0) (.lit 1) => x
  | x => .not x

def Cause.kind : Cause → String
  | .arguments | .ether => "abi"
  | .static => "static-write"
  | .reentry => "reentry"
  | .require _ => "require"
  | .undefined .. => "undefined"
  | .unsolvable .. | .unbalanced .. => "no-solution"
  | .large .. | .outside .. => "result-width"
  | .call .. | .send _ | .create _ => "external-call"
  | .uncovered .. => "debit"

/-- When the call reverts, as a sentence without a full stop. -/
def Revert.condition (p : Spec) (r : Revert) : String :=
  let e := Expr.print p r.known 1
  let place (t : String) (keys : List Expr) := e (.read t keys)
  let text := match r.cause with
    | .arguments => "the calldata does not match the signature"
    | .ether => "ether is sent"
    | .static => "it runs inside a static call and has an effect"
    | .reentry => "another contract calls it while a call of this contract is running"
    | .require t => e t.negation
    | .undefined .sub x y => s!"{e x} < {e y}, so the difference is undefined"
    | .undefined _ _ y => s!"{e y} == 0, so the quotient is undefined"
    | .unsolvable c x t => s!"no {match c with | .only => "" | .least => "least " | .greatest => "greatest "}{x} satisfies {e t}"
    | .large use abi v => s!"{e v} does not fit {abi} in {use}"
    | .call m target => s!"{e target}.{m} fails or returns malformed data"
    | .send target => s!"{e target} does not accept the ether, or there is too little of it"
    | .create c => s!"{c} cannot be created"
    | .uncovered t keys v => s!"{place t keys} at entry does not cover all debits, here {e v}"
    | .outside t keys ty => s!"the new {place t keys} is not below {(ty.bound.map number).getD "its limit"}"
    | .unbalanced t keys _ => s!"no value of {place t keys} satisfies the invariants"
  let path := r.path.map fun b => (if b.taken then b.test else b.test.negation).print p b.known 1
  let data := match r.data with
    | .empty => ""
    | .text m => s!" [\"{m}\"]"
    | .error x es => s!" [{x}({String.intercalate ", " (es.map e)})]"
  text ++ (if path.isEmpty then "" else s!" when {String.intercalate " and " path}") ++ data

def Revert.print (p : Spec) (r : Revert) : String :=
  (if r.line == 0 then "" else s!"line {r.line}: ") ++ r.condition p

/-- All revert conditions of one method. The first ones do not depend on its body. -/
def Method.reverts (p : Spec) (m : Method) : List Revert :=
  let names := m.inputs.flatMap fun s => match s.count with
    | none => [s.name]
    | some n => (List.range n).map fun i => s!"{s.name}[{i}]"
  let known := names.zip (answers m.inputs)
  let guarded := (p.methods ++ p.receive.toList).any (·.body.calls)
  (if m.name == "receive" then [] else [⟨0,[],[],.arguments,.empty⟩]) ++
  (if m.payable then [] else [⟨0,[],[],.ether,.empty⟩]) ++
  (if m.view then [] else [⟨0,[],[],.static,.empty⟩]) ++
  (if guarded then [⟨0,[],[],.reentry,.empty⟩] else []) ++
  (m.body.reverts p (some m.outputs) (fun k e => e.print p k 1) ⟨m.line,[],known⟩).1

end Spec

/-- The constructor, every method and `receive()`, in this order. -/
def Spec.reverts (p : Spec) : List (String × List Spec.Revert) :=
  -- Nobody can call a contract statically or a second time before it exists.
  ("constructor",(p.creation.reverts p).filter fun r => !(r.cause matches .static | .reentry)) ::
    p.methods.map (fun m => (m.canonical,m.reverts p)) ++
    (p.receive.toList.map fun m => ("receive()",m.reverts p))

def Spec.explain (p : Spec) : List String :=
  p.reverts.flatMap fun (title,rs) => s!"{title} reverts if" :: (rs.map ("  " ++ ·.print p)).eraseDups

end Hence.Core
