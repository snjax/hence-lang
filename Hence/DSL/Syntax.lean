import Lean.Elab.Tactic.ElabTerm
import Hence.DSL.Check
import Hence.DSL.Width

namespace Hence.DSL.Syntax
open Lean

declare_syntax_cat fExp
declare_syntax_cat fRule
declare_syntax_cat fItem
declare_syntax_cat fArg
declare_syntax_cat fEventArg
declare_syntax_cat fCall
declare_syntax_cat fEvidence
declare_syntax_cat fApi
declare_syntax_cat fBinding

scoped syntax "boundary" ident "<=" fExp "{" fExp "}" : fExp
syntax ident : fExp
syntax num : fExp
syntax str : fExp
syntax "(" fExp ")" : fExp
syntax ident "(" fExp,* ")" : fExp
syntax:75 fExp:76 " ^ " num : fExp
syntax:65 fExp:65 " + " fExp:66 : fExp
syntax:65 fExp:65 " - " fExp:66 : fExp
syntax:70 fExp:70 " * " fExp:71 : fExp
syntax:70 fExp:70 " / " fExp:71 : fExp
syntax:50 fExp:51 " < " fExp:51 : fExp
syntax:50 fExp:51 " > " fExp:51 : fExp
syntax:50 fExp:51 " <= " fExp:51 : fExp
syntax:50 fExp:51 " >= " fExp:51 : fExp
syntax:50 fExp:51 " == " fExp:51 : fExp
syntax:50 fExp:51 " != " fExp:51 : fExp

syntax ident ":" ident : fArg
syntax ident ":" &"storage" ident : fArg
scoped syntax ("indexed")? ident : fEventArg
scoped syntax "event" ident "(" fEventArg,* ")" : fApi
scoped syntax "error" ident "(" ident,* ")" : fApi
syntax ident ident "(" ident,* ")" ":" ident : fApi
syntax ident "(" ident,* ")" (":" ident)? : fApi
scoped syntax "interface" ident (&"extends" ident)? "{" fApi* "}" : command
scoped syntax "assuming" ident : fEvidence
scoped syntax "certified" ident : fEvidence
syntax "using" ident (fEvidence)? : fBinding
scoped syntax "call" ident "(" fExp,* ")" (fBinding)?
  ("callback" "[" ident,* "]" "during" ident)? : fCall
syntax "let " ident ":" ident " = " fCall : fRule
syntax fCall : fRule
syntax "let " ident " = " fExp : fRule
scoped syntax "require" fCall ("else" ident "(" fExp,* ")")? : fRule
scoped syntax "require" fExp ("&&" fExp)* ("else" ident "(" fExp,* ")")? : fRule
scoped syntax "emit" ident "(" fExp,* ")" : fRule
syntax fExp " = " fExp : fRule
syntax fExp " = " "?" : fRule
syntax fExp " += " fExp : fRule
syntax fExp " -= " fExp : fRule
syntax ident "(" fExp,* ")" : fRule
syntax "if " fExp "{" fRule* "}" : fRule

scoped syntax "guard" &"transient" : fItem
scoped syntax "endpoint" ident fBinding : fItem
scoped syntax "links" (&"distinct")? "{" fArg+ "}" : fItem
scoped syntax "entity" ident "(" &"owner" ":" &"address" ")" (fBinding)? "{" fArg* "}" : fItem
scoped syntax "relation" ident "(" ident "," ident ")" ":" ident : fItem
scoped syntax "state" ident,+ ":" ident : fItem
scoped syntax "parameter" ident "=" num : fItem
scoped syntax "const" ident (":" ident)? "=" fExp : fItem
scoped syntax "event" ident "(" fEventArg,* ")" : fItem
scoped syntax "error" ident "(" ident,* ")" : fItem
scoped syntax "invariant" &"sum" "(" ident ")" "=" fExp : fItem
scoped syntax "invariant" &"each" ident "," fExp : fItem
scoped syntax "invariant" fExp : fItem
scoped syntax "constructor" "(" ")" "{" fRule* "}" : fItem
scoped syntax "transition" ident "(" fArg,* ")" "{" fRule* ("return" fExp)? "}" : fItem
scoped syntax "external" &"pure" ident "(" fArg,* ")" "=" fExp : fItem
scoped syntax "external" &"view" ident "(" fArg,* ")" "=" fExp : fItem
scoped syntax "external" ident "(" fArg,* ")" "=" ident "(" ident,* ")" : fItem
scoped syntax "external" ident "(" fArg,* ")" "{" fRule* ("return" fExp)? "}" : fItem
scoped syntax "contract" ident (&"implements" ident)? "{" fItem* "}" : command
scoped syntax "link" ident ("as" ident)? (&"nonzero")? (&"outsideCancunPrecompiles")?
  "{" (ident ":=" num),+ "}" (&"with" ident ":=" num)* : command

private abbrev Remote := TSyntax `fBinding
private abbrev E := TSyntax `fExp
private abbrev R := TSyntax `fRule
private abbrev Arg := TSyntax `fArg
private abbrev Item := TSyntax `fItem
private structure Value where
  ty : Ty
  code : Term

private instance : Inhabited Value := ⟨⟨.uint, default⟩⟩

private structure Transition where
  name : Name
  args : Array Arg
  rules : Array R
  result : Option E

private structure Env where
  transient : Bool := false
  endpoints : List (Name × Remote) := []
  receivers : List (Name × Remote) := []
  fixed : List (Name × Remote) := []
  objectName : Option Name := none
  fields : Array Name := #[]
  scalars : Array Name := #[]
  -- Formal parameter ↦ contract state name, resolved across nested transitions.
  slots : List (Name × Name) := []
  addresses : Array Name := #[]
  relations : Array Name := #[]
  bindings : List (Name × Value) := []
  constants : List (Name × Value) := []
  transitions : List Transition := []
  guards : Array Term := #[]
  calls : Nat := 0
  arity : Nat := 0

private def typ (s : Env) (x : Ident) : MacroM Ty := do
  if x.getId == `UInt || x.getId == `Nat || x.getId == `uint256 then return .uint
  if x.getId == `Bool || x.getId == `bool then return .bool
  if x.getId == `uint8 then return .uint8
  if x.getId == `address || s.objectName == some x.getId ||
      (s.endpoints.lookup x.getId).isSome then return .address
  Macro.throwErrorAt x "expected UInt, uint8, Bool, address, a declared entity or endpoint"

private def freshType (s : Env) (x : Ident) : MacroM Unit := do
  if [`UInt,`Nat,`uint256,`uint8,`bool,`Bool,`address,`string].contains x.getId ||
      (s.endpoints.lookup x.getId).isSome || s.objectName == some x.getId then
    Macro.throwErrorAt x "duplicate or reserved type"

private def asRemote (s : Env) (id : Ident) (kind : Name) (fixed : Bool := false) : Env :=
  match s.endpoints.lookup kind with
  | none => s
  | some binding =>
    let receivers := (id.getId,binding) :: s.receivers
    {s with receivers, fixed := if fixed then receivers else s.fixed}

private def tyTerm : Ty → MacroM Term
  | .uint => `(Ty.uint)
  | .uintHi => `(Ty.uintHi)
  | .uintLo => `(Ty.uintLo)
  | .uint8 => `(Ty.uint8)
  | .string => `(Ty.string)
  | .bool => `(Ty.bool)
  | .address => `(Ty.address)
  | .unit => `(Ty.unit)

private def string (n : Name) : Term := Syntax.mkStrLit n.toString
private def number (i : Nat) : Term := Syntax.mkNumLit (toString i)
private def names (ns : Array Name) : Array Term := ns.map string

private def eventTerm (s : Env) (n : Ident) (args : Array (TSyntax `fEventArg)) :
    MacroM Term := do
  let mut types := #[]
  let mut flags := #[]
  for arg in args do
    let (t,flag) ← match arg with
      | `(fEventArg| indexed $t:ident) => do pure (t, ← `(true))
      | `(fEventArg| $t:ident) => do pure (t, ← `(false))
      | _ => Macro.throwUnsupported
    types := types.push (← tyTerm (← typ s t))
    flags := flags.push flag
  `(Event.mk $(string n.getId) [$types,*] [$flags,*])

private def errorTerm (s : Env) (n : Ident) (args : Array Ident) : MacroM Term := do
  let types ← args.mapM fun a => do tyTerm (← typ s a)
  `(ErrorDef.mk $(string n.getId) [$types,*])

private def signature (n : Ident) (args : Array Ident) (out : Option Ident)
    (mode : Term) : MacroM Term := do
  let types ← args.mapM fun a => do tyTerm (← typ {} a)
  let result ← match out with
    | none => `(Ty.unit)
    | some x => if x.getId == `string then `(Ty.string) else do tyTerm (← typ {} x)
  `(Signature.mk $(string n.getId) [$types,*] $result $mode)

private def declareInterface (id : Ident) (base : Option Ident) (items : Array (TSyntax `fApi)) :
    MacroM Command := do
  let mut functions := #[]
  let mut events := #[]
  let mut errors := #[]
  for item in items do
    match item with
    | `(fApi| event $n:ident($args,*)) =>
      events := events.push (← eventTerm {} n args.getElems)
    | `(fApi| error $n:ident($args,*)) =>
      errors := errors.push (← errorTerm {} n args.getElems)
    | `(fApi| $kind:ident $n:ident($args,*): $t:ident) =>
      let mode ← if kind.getId == `view then `(Mutability.view)
        else if kind.getId == `pure then `(Mutability.pure)
        else Macro.throwErrorAt kind "expected view or pure"
      functions := functions.push (← signature n args.getElems (some t) mode)
    | `(fApi| $n:ident($args,*) $[: $t:ident]?) =>
      functions := functions.push (← signature n args.getElems t (← `(Mutability.nonpayable)))
    | _ => Macro.throwUnsupported
  let body ← match base with
    | none => `(Interface.mk [$functions,*] [$events,*] [$errors,*])
    | some parent => `(Interface.mk
        (Interface.functions $parent ++ [$functions,*])
        (Interface.events $parent ++ [$events,*])
        (Interface.errors $parent ++ [$errors,*]))
  let decl ← `(def $id:ident : Interface := $body)
  let proof := mkIdentFrom id (id.getId ++ `checked)
  let check ← `(theorem $proof:ident : Interface.valid $id = true := by decide +kernel)
  return ⟨mkNullNode #[decl.raw, check.raw]⟩

private def bind (s : Env) (x : Ident) (v : Value) : MacroM Env := do
  let n := x.getId
  if !n.isAtomic || [`zero,`true,`false].contains n || (s.bindings.lookup n).isSome ||
      s.scalars.contains n || s.addresses.contains n || s.relations.contains n ||
      s.transitions.any (·.name == n) then
    Macro.throwErrorAt x "name already used or reserved"
  return {s with bindings := (n,v) :: s.bindings}

private def checkTy (stx : Lean.Syntax) (v : Value) (ty : Ty) : MacroM Term := do
  if v.ty != ty then Macro.throwErrorAt stx s!"expected {ty.abi}, found {v.ty.abi}"
  return v.code

private def lookup (s : Env) (x : Ident) : MacroM Value := do
  if let some v := s.bindings.lookup x.getId then return v
  if x.getId == `true then return ⟨.bool, ← `(Expr.boolean true)⟩
  if x.getId == `false then return ⟨.bool, ← `(Expr.boolean false)⟩
  if x.getId == `zero then return ⟨.address, ← `(Expr.addr 0)⟩
  if x.getId == `msg.sender then return ⟨.address, ← `(Expr.sender)⟩
  if s.scalars.contains x.getId then return ⟨.uint, ← `(Expr.scalar $(string x.getId))⟩
  if s.addresses.contains x.getId then return ⟨.address, ← `(Expr.scalar $(string x.getId))⟩
  Macro.throwErrorAt x "unknown binding"

private def bin (x y : Value) (ref : Lean.Syntax) (ty out : Ty)
    (f : Term → Term → MacroM Term) : MacroM Value := do
  return ⟨out, ← f (← checkTy ref x ty) (← checkTy ref y ty)⟩

private partial def expr (s : Env) (e : E) : MacroM Value := do
  match e with
  | `(fExp| boundary $i:ident <= $upper:fExp { $p:fExp }) =>
    let bound ← checkTy upper (← expr s upper) .uint
    let index := number s.arity
    let localEnv ← bind {s with arity := s.arity + 1} i ⟨.uint, ← `(Expr.arg $index)⟩
    let test ← checkTy p (← expr localEnv p) .bool
    return ⟨.uint, ← `(Expr.boundary $index $bound $test)⟩
  | `(fExp| ($x:fExp)) => expr s x
  | `(fExp| $n:num) => return ⟨.uint, ← `(Expr.lit $n)⟩
  | `(fExp| $v:str) => return ⟨.string, ← `(Expr.text $v)⟩
  | `(fExp| $n:ident) =>
    if n.getId.isAtomic || n.getId == `msg.sender then return ← lookup s n
    let base := mkIdentFrom n n.getId.getPrefix
    let f := Name.mkSimple n.getId.getString!
    unless s.fields.contains f do Macro.throwErrorAt n "unknown entity field"
    let a ← checkTy base (← lookup s base) .address
    return ⟨.uint, ← `(Expr.field $(string f) $a)⟩
  | `(fExp| $n:ident($a:fExp)) =>
    if n.getId == `address then
      let `(fExp| $i:num) := a | Macro.throwErrorAt a "address expects a literal"
      unless i.getNat < 2^160 do Macro.throwErrorAt a "address exceeds 160 bits"
      return ⟨.address, ← `(Expr.addr $i)⟩
    if n.getId == `uint8 then
      let `(fExp| $i:num) := a | Macro.throwErrorAt a "uint8 expects a literal"
      return ⟨.uint8, ← `(Expr.byte $i)⟩
    unless s.objectName == some n.getId do Macro.throwErrorAt n "expected the entity constructor"
    return ⟨.address, ← checkTy a (← expr s a) .address⟩
  | `(fExp| $n:ident($a:fExp, $b:fExp)) =>
    unless s.relations.contains n.getId do Macro.throwErrorAt n "expected a relation"
    let x ← checkTy a (← expr s a) .address
    let y ← checkTy b (← expr s b) .address
    return ⟨.uint, ← `(Expr.relation $(string n.getId) $x $y)⟩
  | `(fExp| $x:fExp ^ $n:num) =>
    let `(fExp| $b:num) := x | Macro.throwErrorAt x "exponentiation expects literals"
    return ⟨.uint, ← `(Expr.lit ($b ^ $n))⟩
  | `(fExp| $x:fExp + $y:fExp) => bin (← expr s x) (← expr s y) e .uint .uint fun a b => `(Expr.add $a $b)
  | `(fExp| $x:fExp - $y:fExp) => bin (← expr s x) (← expr s y) e .uint .uint fun a b => `(Expr.sub $a $b)
  | `(fExp| $x:fExp * $y:fExp) => bin (← expr s x) (← expr s y) e .uint .uint fun a b => `(Expr.mul $a $b)
  | `(fExp| $x:fExp / $y:fExp) => bin (← expr s x) (← expr s y) e .uint .uint fun a b => `(Expr.div $a $b)
  | `(fExp| $x:fExp < $y:fExp) => bin (← expr s x) (← expr s y) e .uint .bool fun a b => `(Expr.lt $a $b)
  | `(fExp| $x:fExp > $y:fExp) => bin (← expr s x) (← expr s y) e .uint .bool fun a b => `(Expr.lt $b $a)
  | `(fExp| $x:fExp <= $y:fExp) => bin (← expr s x) (← expr s y) e .uint .bool fun a b => `(Expr.le $a $b)
  | `(fExp| $x:fExp >= $y:fExp) => bin (← expr s x) (← expr s y) e .uint .bool fun a b => `(Expr.le $b $a)
  | `(fExp| $x:fExp == $y:fExp) =>
    let a ← expr s x
    bin a (← expr s y) e a.ty .bool fun a b => `(Expr.eq $a $b)
  | `(fExp| $x:fExp != $y:fExp) =>
    let a ← expr s x
    bin a (← expr s y) e a.ty .bool fun a b => `(Expr.ne $a $b)
  | _ => Macro.throwErrorAt e "use a let binding to name the result of a transition"

private def notice (s : Env) (n : Ident) (args : Array E) : MacroM Term := do
  let vs ← args.mapM (expr s)
  let types ← vs.mapM (tyTerm ·.ty)
  let codes := vs.map (·.code)
  `(Notice.mk $(string n.getId) [$types,*] [$codes,*])

private def rule (s : Env) (cl : Term) : MacroM Term := do
  let gs := s.guards
  `(Rule.mk [$gs,*] $cl)

private def predicate (s : Env) (e : E) : MacroM Term := do
  checkTy e (← expr s e) .bool

private def requirements (s : Env) (e : E) : MacroM (Array Term) := do
  if let `(fExp| $fn:ident($args,*)) := e then
    if fn.getId == `fits && !s.relations.contains fn.getId && s.objectName != some fn.getId then
      let terms := args.getElems
      unless 2 ≤ terms.size && terms.size ≤ 17 do
        Macro.throwErrorAt e "fits expects an unsigned type and 1 to 16 UInt expressions"
      let `(fExp| $t:ident) := terms[0]! | Macro.throwErrorAt e "expected uintN"
      let some bits := unsignedWidth? t.getId.toString
        | Macro.throwErrorAt t "fits expects uint8 through uint256 in multiples of 8"
      let bound := number (2^bits)
      return ← (terms.extract 1 terms.size).mapM fun v => do
        let operand ← checkTy v (← expr s v) .uint
        `(Expr.lt $operand (Expr.lit $bound))
  return #[← predicate s e]

private def write (s : Env) (x : E) (effect : Term) : MacroM Term := do
  match x with
  | `(fExp| $n:ident) =>
    if n.getId.isAtomic && !(s.scalars.contains n.getId || s.addresses.contains n.getId ||
        (s.slots.lookup n.getId).isSome) then
      Macro.throwErrorAt n "assign to a state variable, entity field or relation"
  | `(fExp| $n:ident($_:fExp, $_:fExp)) =>
    unless s.relations.contains n.getId do Macro.throwErrorAt n "expected a relation"
  | _ => Macro.throwErrorAt x "expected a state variable, field or relation"
  `(Clause.write $((← expr s x).code) $effect)

private def simple (s : Env) (x : R) : MacroM Term := do
  match x with
  | `(fRule| emit $n:ident($args,*)) => `(Clause.emit $(← notice s n args.getElems))
  | `(fRule| $i:fExp = ?) => write s i (← `(Change.unknown))
  | `(fRule| $i:fExp = $v:fExp) => write s i (← `(Change.assign $((← expr s v).code)))
  | `(fRule| $i:fExp += $v:fExp) => write s i (← `(Change.credit $((← expr s v).code)))
  | `(fRule| $i:fExp -= $v:fExp) => write s i (← `(Change.debit $((← expr s v).code)))
  | _ => Macro.throwErrorAt x "unknown action"

private def plain (arg : Arg) : MacroM (Ident × Ident) := do
  let `(fArg| $n:ident : $t:ident) := arg
    | Macro.throwErrorAt arg "storage parameters are internal to a transition"
  return (n,t)

/-- Only a named state variable or a forwarded storage parameter has a
    writable location. A by-value parameter and a let binding never do. -/
private def slot (s : Env) (e : E) : Option Name := do
  let `(fExp| $n:ident) := e | none
  if s.scalars.contains n.getId then return n.getId
  s.slots.lookup n.getId

private def arguments (s : Env) (args : Array Arg) (internal := false)
    (actual : Option (Array (Value × Option Name)) := none) : MacroM (Env × Array Term) := do
  let mut env := if actual.isSome then s else {s with arity := args.size}
  let mut inputs := #[]
  for arg in args, i in [0:args.size] do
    let (n,t) ← if let `(fArg| $n:ident : storage $t:ident) := arg then do
      unless internal do Macro.throwErrorAt arg "storage parameters are internal to a transition"
      unless [`UInt, `Nat].contains t.getId do Macro.throwErrorAt t "storage parameters use UInt"
      let key ← match actual with
        | none => pure n.getId
        | some vs => do
          let some key := vs[i]!.2
            | Macro.throwErrorAt arg "pass a UInt state variable to a storage parameter"
          pure key
      if env.slots.any (·.2 == key) then
        Macro.throwErrorAt arg "storage parameters must refer to different state variables"
      env := {env with slots := (n.getId,key) :: env.slots}
      pure (n,t)
    else plain arg
    let ty ← typ s t
    let v ← match actual with
      | some vs => do pure (← checkTy arg vs[i]!.1 ty)
      | none => `(Expr.arg $(number i))
    inputs := inputs.push (← tyTerm ty)
    env := asRemote (← bind env n ⟨ty, v⟩) n t.getId
  return (env,inputs)

private def instantiate (s : Env) (fn : Ident) (tr : Transition) (es : Array E) :
    MacroM (Env × Array Value) := do
  if tr.args.size != es.size then Macro.throwErrorAt fn "wrong transition argument count"
  let args ← es.mapM fun e => do return (← expr s e, slot s e)
  let above := (s.transitions.dropWhile (·.name != tr.name)).drop 1
  let locals := {s with bindings := s.constants, receivers := s.fixed, transitions := above, slots := []}
  let (inner,_) ← arguments locals tr.args true (some args)
  return (inner, args.map (·.1))

private def interaction (s : Env) (x : TSyntax `fCall) (ty : Ty) : MacroM Term := do
  if !s.guards.isEmpty then
    Macro.throwErrorAt x "conditional calls need their own external phase"
  let `(fCall| call $path:ident($args,*) $[$explicit:fBinding]?
    $[callback [$allowed,*] during $phase:ident]?) := x | Macro.throwUnsupported
  if path.getId.isAtomic then Macro.throwErrorAt path "use target.method(arguments)"
  let target := mkIdentFrom path path.getId.getPrefix
  let receiver ← checkTy target (← lookup s target) .address
  let spec ← match s.receivers.lookup target.getId, explicit with
    | some spec, none | none, some spec => pure spec
    | none, none => Macro.throwErrorAt target "declare an endpoint or supply its ABI with using"
    | some _, some spec => Macro.throwErrorAt spec "the endpoint already declares its interface and evidence"
  let `(fBinding| using $api:ident $[$evidence:fEvidence]?) := spec | Macro.throwUnsupported
  let methodName := string (Name.mkSimple path.getId.getString!)
  let sig ← `(Interface.select $api $methodName $(← tyTerm ty) (by decide +kernel))
  let values ← args.getElems.mapM fun arg => do return (← expr s arg).code
  let dep ← match evidence with
    | none => `(Dependency.abi)
    | some e => match e with
      | `(fEvidence| assuming $label:ident) => `(Dependency.assumed $(string label.getId))
      | `(fEvidence| certified $label:ident) => `(Dependency.certified $(string label.getId))
      | _ => Macro.throwUnsupported
  let policy ← match phase,allowed with
    | some p,some callbacks => do
      let labels := names (callbacks.getElems.map (·.getId))
      `(Policy.callback [$labels,*] $(string p.getId))
    | _,_ => `(Policy.closed)
  rule s (← `(Clause.call (Interaction.mk $receiver $sig [$values,*] $dep $policy)))

private abbrev Bindings := Array (Ident × Term)

/-- Share expression syntax during elaboration. The generated let bindings
    are ordinary reducible Lean terms, never storage or ABI parameters. -/
private def shared (v : Value) (name : Ident) : MacroM (Value × (Ident × Term)) := do
  let n ← withFreshMacroScope <| MonadQuotation.addMacroScope `dslExpression
  let id := mkIdentFrom name n
  return (⟨v.ty, id⟩,(id,v.code))

private def wrap (lets : Bindings) (term : Term) : MacroM Term :=
  lets.foldrM (fun (id,val) t => `(let $id:ident : Expr := $val; $t)) term

/-- Bind parameters by value once, then expand only earlier declarations.
    A transition body cannot capture local names at its call site. -/
private partial def block (env : Env) (xs : Array R) (ret : Option E) :
    MacroM (Array Term × Option Value × Nat × Bindings) := do
  let mut s := env
  let mut lets := #[]
  let mut rules : Array Term := #[]
  for x in xs do
    if let `(fRule| if $p:fExp { $nested:fRule* }) := x then
      let inner := {s with guards := s.guards.push (← predicate s p)}
      let (rs,_,_,bindings) ← block inner nested none
      lets := lets ++ bindings
      rules := rules ++ rs
      continue
    if let `(fRule| require $op:fCall $[else $err:ident($args,*)]?) := x then
      rules := rules.push (← interaction s op .bool)
      let failure ← match err, args with
        | some n,some values => `(some $(← notice s n values.getElems))
        | _,_ => `(none)
      let test ← `(Expr.response $(number s.calls))
      rules := rules.push (← rule s (← `(Clause.require $test $failure)))
      s := {s with calls := s.calls + 1}
      continue
    if let `(fRule| require $p:fExp $[&& $ps:fExp]* $[else $err:ident($args,*)]?) := x then
      let failure ← match err, args with
        | some n,some values => `(some $(← notice s n values.getElems))
        | _,_ => `(none)
      for condition in #[p] ++ ps do
        for test in ← requirements s condition do
          rules := rules.push (← rule s (← `(Clause.require $test $failure)))
      continue
    if let `(fRule| let $id:ident : $t:ident = $op:fCall) := x then
      let ty ← typ s t
      rules := rules.push (← interaction s op ty)
      s := asRemote (← bind s id ⟨ty, ← `(Expr.response $(number s.calls))⟩) id t.getId
      s := {s with calls := s.calls + 1}
      continue
    if let `(fRule| $op:fCall) := x then
      rules := rules.push (← interaction s op .unit)
      s := {s with calls := s.calls + 1}
      continue
    let invocation := match x with
      | `(fRule| let $id:ident = $fn:ident($es,*)) => some (some id,fn, es.getElems)
      | `(fRule| $fn:ident($es,*)) => some (none,fn, es.getElems)
      | _ => none
    if let some (id,fn,es) := invocation then
      if let some tr := s.transitions.find? (·.name == fn.getId) then
        let (inner,args) ← instantiate s fn tr es
        for v in args do
          rules := rules.push (← rule s (← `(Clause.check $(v.code))))
        let (rs,result,calls,bindings) ← block inner tr.rules tr.result
        lets := lets ++ bindings
        s := {s with calls}
        rules := rules ++ rs
        if let some name := id then
          let some v := result | Macro.throwErrorAt fn "this transition has no return value"
          let (ref,binding) ← shared v name
          lets := lets.push binding
          s ← bind s name ref
          rules := rules.push (← rule s (← `(Clause.check $(ref.code))))
        else if let some v := result then
          rules := rules.push (← rule s (← `(Clause.check $(v.code))))
        continue
      if id.isNone then Macro.throwErrorAt fn "use an earlier internal transition here"
    if let `(fRule| let $id:ident = $v:fExp) := x then
      let (value,binding) ← shared (← expr s v) id
      lets := lets.push binding
      rules := rules.push (← rule s (← `(Clause.check $(value.code))))
      s ← bind s id value
      if let `(fExp| $prior:ident) := v then
        if let some remote := s.receivers.lookup prior.getId then
          s := {s with receivers := (id.getId,remote) :: s.receivers}
      continue
    rules := rules.push (← rule s (← simple s x))
  return (rules, ← ret.mapM (expr s), s.calls, lets)

private def finishMethod (s : Env) (id : Ident) (inputs : Array Term) (mode : Term)
    (body : Array R) (ret : Option E) : MacroM Term := do
  let (rules, result, _, lets) ← block s body ret
  let v := result.getD ⟨.unit, ← `(Expr.lit 0)⟩
  let statements ← if s.transient then `(guardCalls [$rules,*]) else `([$rules,*])
  wrap lets (← `(Method.mk (Signature.mk $(string id.getId) [$inputs,*] $(← tyTerm v.ty) $mode)
    $statements $(v.code)))

private def expandMethod (s : Env) (id : Ident) (args : Array Arg) (mode : Term)
    (body : Array R) (ret : Option E) : MacroM Term := do
  let (inner, inputs) ← arguments s args
  finishMethod inner id inputs mode body ret

private def method (s : Env) (m : Item) : MacroM Term := do
  match m with
  | `(fItem| external pure $id:ident($args,*) = $e:fExp) =>
    expandMethod s id args.getElems (← `(Mutability.pure)) #[] (some e)
  | `(fItem| external view $id:ident($args,*) = $e:fExp) =>
    expandMethod s id args.getElems (← `(Mutability.view)) #[] (some e)
  | `(fItem| external $id:ident($args,*) = $fn:ident($names:ident,*)) =>
    -- Specialization substitutes total names only. Ordinary calls inside
    -- the template still check partial arithmetic before running the body.
    let some tr := s.transitions.find? (·.name == fn.getId)
      | Macro.throwErrorAt fn "use an earlier internal transition here"
    let (outer,inputs) ← arguments s args.getElems
    let es ← names.getElems.mapM fun (name : Ident) => do
      unless name.getId.isAtomic || name.getId == `msg.sender do
        Macro.throwErrorAt name "pass a name to specialize a transition"
      `(fExp| $name:ident)
    let (inner,_) ← instantiate outer fn tr es
    finishMethod inner id inputs (← `(Mutability.nonpayable)) tr.rules tr.result
  | `(fItem| external $id:ident($args,*) { $xs:fRule* $[return $v:fExp]? }) =>
    expandMethod s id args.getElems (← `(Mutability.nonpayable)) xs v
  | _ => Macro.throwErrorAt m "expected an external method"

private def child (id : Ident) (suffix : Name) : Ident :=
  mkIdentFrom id (id.getId ++ suffix)

/-- A template compiles once to a family of closed syntax trees. Address roles
    are named fields and are absent from both the storage and the calldata.
    Optional Nat parameters have defaults. Their values specialize the AST
    independently of the address-only distinctness and precompile checks. -/
private def family (id cfg : Ident) (fields : Array Ident) (distinct : Bool)
    (api : Option Ident) (body : Term) (params : Array Ident) (defaults : Array (TSyntax `num)) :
    MacroM Command := do
  let ty := child id `Links
  let args := child ty `addresses
  let valid := child ty `valid
  let build := child id `bind
  let required := child id `requiredABI
  let decl ← `(structure $ty:ident where
    $[$fields:ident : Nat]*)
  let projections ← fields.mapM fun field => `($cfg.$field)
  let all ← `(def $args:ident ($cfg:ident : $ty) : List Nat := [$projections,*])
  let nodup ← if distinct then `(decide ($args $cfg).Nodup) else `(true)
  let ok ← `(def $valid:ident ($cfg:ident : $ty) : Bool :=
    ($args $cfg).all (fun n => n < 2^160) && $nodup)
  let make ← `(abbrev $build:ident ($cfg:ident : $ty) (_valid : $valid $cfg = true)
      $[($params:ident : Nat := $defaults:num)]* : Contract := $body)
  let check ← match api with
    | some a => `(def $required:ident (c : Contract) := c.implementsABI $a)
    | none => `(def $required:ident (c : Contract) := c.abi.valid)
  return ⟨mkNullNode #[decl.raw,all.raw,ok.raw,make.raw,check.raw]⟩

/-- Ordinary addresses use all 160 bits. The two extra deployment checks
    are independent because zero is not a Cancun precompile. -/
def addressPolicy (addresses : List Nat) (nonzero outside : Bool) : Bool :=
  addresses.all fun n =>
    n < 2^160 && (!nonzero || n != 0) && (!outside || !(1 ≤ n && n ≤ 10))

private def linked (id instanceId : Ident) (keys : Array Ident) (values : Array (TSyntax `num))
    (nonzero outside : Bool) (params : Array Ident) (arguments : Array (TSyntax `num)) :
    MacroM Command := do
  let ty := child id `Links
  let cfg := child instanceId `links
  let valid := child ty `valid
  let checked := child instanceId `checked
  let wiring := child instanceId `wiring
  let policy := child instanceId `policy
  let args := child ty `addresses
  let build := child id `bind
  let required := child id `requiredABI
  let conforms := child instanceId `abiChecked
  for v in values do
    if v.getNat ≥ 2^160 then Macro.throwErrorAt v "address exceeds 160 bits"
    if nonzero && v.getNat == 0 then Macro.throwErrorAt v "zero address excluded by link policy"
    if outside && 1 ≤ v.getNat && v.getNat ≤ 10 then
      Macro.throwErrorAt v "Cancun precompile excluded by link policy"
  let decl ← `(abbrev $cfg:ident : $ty := { $[$keys:ident := $values:num],* })
  let ok ← `(theorem $wiring:ident : $valid $cfg = true := by decide +kernel)
  let nz ← if nonzero then `(true) else `(false)
  let out ← if outside then `(true) else `(false)
  let addresses ← `(theorem $policy:ident : addressPolicy ($args $cfg) $nz $out = true :=
    by decide +kernel)
  let mut settings : Array Term := #[]
  for name in params, value in arguments do
    let arg ← `(Lean.Parser.Term.namedArgument| ($name:ident := $value:num))
    settings := settings.push ⟨arg.raw⟩
  let defn ← `(def $instanceId:ident : Contract := $build $cfg $wiring $settings*)
  let check ← `(theorem $checked:ident : Contract.valid $instanceId = true := by decide +kernel)
  let abi ← `(theorem $conforms:ident : $required $instanceId = true := by decide +kernel)
  return ⟨mkNullNode #[decl.raw,ok.raw,addresses.raw,defn.raw,check.raw,abi.raw]⟩

private def decls (id : Ident) (api : Option Ident) (items : Array Item) : MacroM Command := do
  let locks := items.filter fun item => match item with
    | `(fItem| guard transient) => true
    | _ => false
  if locks.size > 1 then Macro.throwErrorAt id "duplicate transient guard"
  let mut s : Env := {transient := !locks.isEmpty}
  let cfg := mkIdentFrom id (← withFreshMacroScope <| MonadQuotation.addMacroScope `links)
  let mut linkedFields := #[]
  let mut params := #[]
  let mut defaults := #[]
  let mut distinct := false
  let mut methods : Array Term := #[]
  let mut invariants : Array Term := #[]
  let mut creation := none
  let mut events : Array Term := #[]
  let mut errors : Array Term := #[]
  for item in items do
    match item with
    | `(fItem| guard transient) => pure ()
    | `(fItem| links $[distinct%$d]? { $fields:fArg* }) =>
      unless linkedFields.isEmpty do Macro.throwErrorAt item "duplicate links"
      distinct := d.isSome
      for field in fields do
        let (name,kind) ← plain field
        unless (← typ s kind) == .address do
          Macro.throwErrorAt kind "a linked role must be an address, endpoint or entity"
        s ← bind s name ⟨.address, ← `(Expr.addr $cfg.$name)⟩
        s := asRemote {s with constants := s.bindings} name kind.getId true
        linkedFields := linkedFields.push name
    | `(fItem| endpoint $n:ident $spec:fBinding) =>
      freshType s n
      s := {s with endpoints := (n.getId,spec) :: s.endpoints}
    | `(fItem| entity $n:ident(owner: address) $[$spec:fBinding]? { $fields:fArg* }) =>
      freshType s n
      if let some remote := spec then
        s := {s with endpoints := (n.getId,remote) :: s.endpoints}
      if s.objectName.isSome then Macro.throwErrorAt n "only one entity type is supported"
      s := {s with objectName := some n.getId}
      for f in fields do
        let (name,t) ← plain f
        unless [`UInt, `Nat].contains t.getId do Macro.throwErrorAt t "entity fields use UInt"
        s := {s with fields := s.fields.push name.getId}
    | `(fItem| state $ns:ident,* : $t:ident) =>
      let ty ← typ s t
      for n in ns.getElems do
        if (s.bindings.lookup n.getId).isSome then Macro.throwErrorAt n "state shadows a binding"
        if s.scalars.contains n.getId || s.addresses.contains n.getId then
          Macro.throwErrorAt n "duplicate state variable"
        match ty with
        | .uint => s := {s with scalars := s.scalars.push n.getId}
        | .address =>
          s := asRemote {s with addresses := s.addresses.push n.getId} n t.getId true
        | _ => Macro.throwErrorAt t "state variables use UInt or address"
    | `(fItem| relation $n:ident ($a:ident, $b:ident) : $t:ident) =>
      unless [`UInt, `Nat].contains t.getId do Macro.throwErrorAt t "relation fields use UInt"
      if (s.bindings.lookup n.getId).isSome then Macro.throwErrorAt n "relation shadows a binding"
      if s.objectName != some a.getId || s.objectName != some b.getId then
        Macro.throwErrorAt n "relation keys must have the entity type"
      s := {s with relations := s.relations.push n.getId}
    | `(fItem| parameter $n:ident = $v:num) =>
      s ← bind s n ⟨.uint, ← `(Expr.lit $n)⟩
      s := {s with constants := s.bindings}
      params := params.push n
      defaults := defaults.push v
    | `(fItem| const $n:ident $[: $kind:ident]? = $v:fExp) =>
      let value ← expr {bindings := s.constants} v
      if let some t := kind then
        let _ ← checkTy v value (← typ s t)
        s := asRemote s n t.getId true
      let exprCode ← match value.ty with
        | .uint => `(Expr.lit (Expr.constant $(value.code) (by decide +kernel)))
        | .address =>
          if let `(fExp| $f:ident($_:fExp)) := v then
            unless f.getId == `address do Macro.throwErrorAt v "use an address literal"
            pure value.code
          else Macro.throwErrorAt v "use an address literal"
        | _ => Macro.throwErrorAt v "expected a UInt constant or an address literal"
      s ← bind s n ⟨value.ty,exprCode⟩
      s := {s with constants := s.bindings}
    | `(fItem| invariant sum($path:ident) = $e:fExp) =>
      unless s.objectName == some path.getId.getPrefix do Macro.throwErrorAt path "expected Entity.field"
      let f := string (Name.mkSimple path.getId.getString!)
      invariants := invariants.push (← `(Invariant.sum $f $((← expr s e).code)))
    | `(fItem| invariant each $x:ident, $p:fExp) =>
      let t ← bind {s with arity := 1} x ⟨.address, ← `(Expr.arg 0)⟩
      invariants := invariants.push (← `(Invariant.every $(← predicate t p)))
    | `(fItem| invariant $p:fExp) =>
      invariants := invariants.push (← `(Invariant.holds $(← predicate s p)))
    | `(fItem| event $n:ident($args,*)) =>
      if api.isSome then Macro.throwErrorAt item "declare events on the imported interface"
      events := events.push (← eventTerm s n args.getElems)
    | `(fItem| error $n:ident($args,*)) =>
      if api.isSome then Macro.throwErrorAt item "declare errors on the imported interface"
      errors := errors.push (← errorTerm s n args.getElems)
    | `(fItem| constructor() { $xs:fRule* }) =>
      if creation.isSome then Macro.throwErrorAt item "duplicate constructor"
      let (rules,_,_,lets) ← block s xs none
      let statements ← if s.transient then `(guardCalls [$rules,*]) else `([$rules,*])
      creation := some (← wrap lets statements)
    | `(fItem| transition $n:ident($args,*) { $xs:fRule* $[return $v:fExp]? }) =>
      if (s.bindings.lookup n.getId).isSome then Macro.throwErrorAt n "transition shadows a binding"
      if s.transitions.any (·.name == n.getId) || s.relations.contains n.getId then
        Macro.throwErrorAt n "duplicate transition or relation"
      let (inner,_) ← arguments s args.getElems true
      let _ ← block inner xs v
      s := {s with transitions := ⟨n.getId,args.getElems,xs,v⟩ :: s.transitions}
    | _ => methods := methods.push (← method s item)
  let init := creation.getD (← `([]))
  let ev ← match api with
    | some a => `(Interface.events $a)
    | none => `([$events,*])
  let er ← match api with
    | some a => `(Interface.errors $a)
    | none => `([$errors,*])
  let scalars := names s.scalars
  let addresses := names s.addresses
  let fields := names s.fields
  let relations := names s.relations
  let lock ← if s.transient then `(true) else `(false)
  let body ← `(({
    name := $(string id.getId)
    scalars := [$scalars,*]
    addresses := [$addresses,*]
    fields := [$fields,*]
    relations := [$relations,*]
    invariants := [$invariants,*]
    creation := $init
    methods := [$methods,*]
    events := $ev
    errors := $er
    «transient» := $lock } : Contract))
  unless linkedFields.isEmpty do return ← family id cfg linkedFields distinct api body params defaults
  unless params.isEmpty do Macro.throwErrorAt id "parameters require a linked family"
  let decl ← `(def $id:ident : Contract := $body)
  let proof := mkIdentFrom id (id.getId ++ `checked)
  let goal ← match api with
    | some a => `(Contract.implementsABI $id $a)
    | none => `(Contract.valid $id)
  let check ← `(theorem $proof:ident : $goal = true := by decide +kernel)
  return ⟨mkNullNode #[decl.raw, check.raw]⟩

macro_rules
  | `(interface $id:ident $[extends $base:ident]? { $items:fApi* }) => declareInterface id base items
  | `(link $id:ident $[as $alias:ident]? $[nonzero%$nz]? $[outsideCancunPrecompiles%$out]?
        { $[$keys:ident := $values:num],* } $[with $params:ident := $arguments:num]*) =>
    linked id (alias.getD id) keys values nz.isSome out.isSome params arguments
  | `(contract $id:ident $[implements $api:ident]? { $items:fItem* }) => decls id api items

end Hence.DSL.Syntax
