import ProtocolCore

namespace Protocol.Syntax
open Lean

declare_syntax_cat mathVal
declare_syntax_cat mathTest
declare_syntax_cat clause
declare_syntax_cat memberSpec
declare_syntax_cat mathArg
declare_syntax_cat mathConst

syntax ident : mathVal
syntax str : mathVal
syntax num : mathVal
syntax ident "(" mathVal,* ")" : mathVal
syntax "(" mathVal ")" : mathVal
syntax:65 mathVal:65 " + " mathVal:66 : mathVal
syntax:70 mathVal:70 " * " mathVal:71 : mathVal
syntax mathVal " != " mathVal : mathTest
syntax mathVal " >= " mathVal : mathTest
syntax mathVal " == " mathVal : mathTest
syntax "let " ident " = " mathVal : clause
scoped syntax "require" mathTest "else" ident "(" mathVal,* ")" : clause
scoped syntax "emit" ident "(" mathVal,* ")" : clause
syntax mathVal " = " mathVal : clause
syntax mathVal " = " "?" : clause
syntax mathVal " += " mathVal : clause
syntax mathVal " -= " mathVal : clause
syntax ident "(" mathVal,* ")" : clause
syntax "if " mathTest "{" clause* "}" : clause
syntax ident ":" ident : mathArg
scoped syntax "external" "view" ident "(" mathArg,* ")" "=" mathVal : memberSpec
scoped syntax "external" ident "(" mathArg,* ")" "{" clause* "return" mathVal "}" : memberSpec
scoped syntax "transition" ident "(" mathArg,* ")" "{" clause* "}" : memberSpec
scoped syntax "transition" ident "(" mathArg,* ")" ":" &"Nat" "{" clause* "return" mathVal "}" : memberSpec
scoped syntax "const " ident "=" term : mathConst
scoped syntax "contract " ident "implements " ident "{"
  "entity" ident "(" &"owner" ":" &"address" ")" "{" (ident ":" &"Nat")* "}"
  ("relation" ident "(" ident "," ident ")" ":" &"Nat")*
  mathConst*
  "invariant " &"sum" "(" ident ")" "=" ident
  ("constructor" "(" ")" "{" clause* "}")?
  memberSpec* "}" : command

private abbrev Val := TSyntax `mathVal
private abbrev Stmt := TSyntax `clause
private structure Scope where
  obj : Ident
  api : Ident
  fields : Array Name
  pairs : Array Name
  locals : Array Name := #[]
  transitions : Array Name := #[]
  returning : Array Name := #[]

private def ctx := mkIdent `context
private def key := mkIdent `Key
private def zeroId := mkIdent `zero
private def mkStr (n : Name) : Term := Syntax.mkStrLit n.toString
private def entry (s : Scope) (n : Ident) := mkIdentFrom n (s.api.getId ++ n.getId)
private def cell (n : Name) := mkIdent (`Key ++ n)

private def checkLocal (s : Scope) (n : Ident) : MacroM Unit := do
  unless s.locals.contains n.getId || n.getId == `zero do
    Macro.throwErrorAt n "unknown binding"

private def loc (s : Scope) (v : Val) : MacroM Term := do
  if let `(mathVal| $n:ident($_,*)) := v then
    if s.transitions.contains n.getId then
      Macro.throwErrorAt n "a transition is not assignable"
  match v with
  | `(mathVal| $x:ident) =>
    if x.getId.isAtomic then Macro.throwErrorAt x "expected an object field or a binary relation"
    let a := mkIdentFrom x x.getId.getPrefix
    let f := Name.mkSimple x.getId.getString!
    checkLocal s a
    unless s.fields.contains f do Macro.throwErrorAt x "unknown field"
    `($(cell f) $a)
  | `(mathVal| $n:ident($a:ident, $b:ident)) =>
    unless s.pairs.contains n.getId do Macro.throwErrorAt n "unknown binary relation"
    checkLocal s a
    checkLocal s b
    `($(cell n.getId) $a $b)
  | _ => Macro.throwErrorAt v "expected an object field or a binary relation"

private partial def val (s : Scope) (v : Val) : MacroM Term := do
  if let `(mathVal| $n:ident($_,*)) := v then
    if s.transitions.contains n.getId then
      Macro.throwErrorAt n "bind the transition result with let in a transition or action"
  match v with
  | `(mathVal| ($x:mathVal)) => val s x
  | `(mathVal| $x:mathVal + $y:mathVal) => `(($(← val s x) : Nat) + ($(← val s y) : Nat))
  | `(mathVal| $x:mathVal * $y:mathVal) => `(($(← val s x) : Nat) * ($(← val s y) : Nat))
  | `(mathVal| $x:ident) =>
    if x.getId.isAtomic then
      unless s.locals.contains x.getId || [`true,`false,`zero].contains x.getId do
        Macro.throwErrorAt x "unknown binding"
      return x
    `(($ctx).read $(← loc s v))
  | `(mathVal| $n:ident($x:ident)) =>
    if n.getId != s.obj.getId || x.getId != `msg.sender then
      Macro.throwErrorAt v "expected the entity of msg.sender"
    `(Protocol.Ref.mk ($ctx).sender)
  | `(mathVal| $_:ident($_,*)) => `(($ctx).read $(← loc s v))
  | `(mathVal| $n:num) => `(($n : Nat))
  | `(mathVal| $x:str) => return x
  | _ => Macro.throwUnsupported

private def test (s : Scope) (t : TSyntax `mathTest) : MacroM Term := do
  match t with
  | `(mathTest| $x:mathVal != $y:mathVal) => `($(← val s x) ≠ $(← val s y))
  | `(mathTest| $x:mathVal >= $y:mathVal) => `($(← val s y) ≤ $(← val s x))
  | `(mathTest| $x:mathVal == $y:mathVal) => `($(← val s x) = $(← val s y))
  | _ => Macro.throwUnsupported

private def message (s : Scope) (kind : String) (n : Ident) (args : Array Val) : MacroM Term := do
  let xs ← args.mapM (val s)
  let types ← xs.mapM fun v => `(Protocol.labelOf $v)
  let codes ← xs.mapM fun v => `(Protocol.Argument.encode $v)
  `(Protocol.notice $(entry s n) $(Syntax.mkStrLit kind) $(mkStr n.getId)
    [$types,*] [$codes,*] (by exact ⟨rfl,rfl⟩))

private def bindName (s : Scope) (x : Ident) : MacroM Scope := do
  if !x.getId.isAtomic || x.getId == `context || x.getId == `zero ||
      s.locals.contains x.getId || s.transitions.contains x.getId then
    Macro.throwErrorAt x "invalid name or duplicate binding"
  return {s with locals := s.locals.push x.getId}

-- Carry the return value through the same lexical scope as the rules.
-- A named call contributes its rules once, even when its value is reused.
private def prepend (part rest : Term) (ret : Option Val) : MacroM Term := do
  if ret.isSome then
    `(let tail := $rest; (Protocol.Rules.combine $part tail.1, tail.2))
  else
    `(Protocol.Rules.combine $part $rest)

private partial def block (s : Scope) (xs : List Stmt) (ret : Option Val := none) : MacroM Term := do
  let x::rest := xs | do
    let empty ← `(({} : Protocol.Rules $key))
    if let some v := ret then return ← `(($empty, $(← val s v)))
    return empty
  if let `(clause| let $n:ident = $v:mathVal) := x then
    let tail ← block (← bindName s n) rest ret
    if let `(mathVal| $fn:ident($args,*)) := v then
      if s.transitions.contains fn.getId then
        unless s.returning.contains fn.getId do
          Macro.throwErrorAt fn "this transition has no return value"
        let vs ← args.getElems.mapM (val s)
        let rules ← `(step.1)
        return ← `(let step := $fn $ctx $vs*; let $n := step.2; $(← prepend rules tail ret))
    return ← `(let $n := $(← val s v); $tail)
  let part ← match x with
    | `(clause| require $p:mathTest else $n:ident($args,*)) => do
      `(Protocol.guard $(← test s p) $(← message s "error" n args.getElems))
    | `(clause| emit $n:ident($args,*)) => do
      `(Protocol.emit $ctx $(← message s "event" n args.getElems))
    | `(clause| $i:mathVal = ?) => do `(Protocol.change $ctx (.unknown $(← loc s i)))
    | `(clause| $i:mathVal = $v:mathVal) => do `(Protocol.change $ctx (.assign $(← loc s i) $(← val s v)))
    | `(clause| $i:mathVal += $v:mathVal) => do `(Protocol.change $ctx (.credit $(← loc s i) $(← val s v)))
    | `(clause| $i:mathVal -= $v:mathVal) => do `(Protocol.change $ctx (.debit $(← loc s i) $(← val s v)))
    | `(clause| if $p:mathTest { $ys:clause* }) => do
      let nested ← block s ys.toList
      `(if $(← test s p) then $nested else ({} : Protocol.Rules $key))
    | `(clause| $n:ident($args,*)) => do
      unless s.transitions.contains n.getId do
        Macro.throwErrorAt n "only internal transitions may be used here"
      let vs ← args.getElems.mapM (val s)
      if s.returning.contains n.getId then `(($n $ctx $vs*).1)
      else `($n $ctx $vs*)
    | _ => Macro.throwUnsupported
  prepend part (← block s rest ret) ret

private inductive Binding where
  | route (endpoint : Term)
  | localStep (id : Name) (returnsNat : Bool)

private def member (s : Scope) (m : TSyntax `memberSpec) : MacroM (Command × Binding) := do
  let (n,args,xs,ret,kind) ← match m with
    | `(memberSpec| transition $n:ident($args,*) { $xs:clause* }) =>
      pure (n,args.getElems,xs,none,"transition")
    | `(memberSpec| transition $n:ident($args,*) : Nat { $xs:clause* return $v:mathVal }) =>
      pure (n,args.getElems,xs,some v,"transition")
    | `(memberSpec| external view $n:ident($args,*) = $v:mathVal) =>
      pure (n,args.getElems,#[],some v,"view")
    | `(memberSpec| external $n:ident($args,*) { $xs:clause* return $v:mathVal }) =>
      pure (n,args.getElems,xs,some v,"nonpayable")
    | _ => Macro.throwUnsupported
  let mut env := s
  let mut names : Array Ident := #[]
  let mut types : Array Term := #[]
  let mut inputs : Array Term := #[]
  let mut labels : Array Term := #[]
  let load := mkIdent `loadWord
  for arg in args do
    let `(mathArg| $x:ident : $t:ident) := arg | Macro.throwUnsupported
    env ← bindName env x
    let off := Syntax.mkNumLit (toString (4 + names.size*32))
    names := names.push x
    if t.getId == s.obj.getId then
      types := types.push (← `(Protocol.Ref))
      inputs := inputs.push (← `(Protocol.Ref.mk ($load $off)))
      labels := labels.push (← `("address"))
    else if t.getId == `Nat then
      types := types.push (← `(Nat))
      inputs := inputs.push (← `($load $off))
      labels := labels.push (← `("uint256"))
    else Macro.throwErrorAt t "expected the declared entity or Nat"
  let body ← block env xs.toList ret
  if kind == "transition" then
    if s.pairs.contains n.getId then Macro.throwErrorAt n "name already used by a relation"
    let ty ← if ret.isSome then `(Protocol.Rules $key × Nat) else `(Protocol.Rules $key)
    let decl ← `(def $n:ident ($ctx : Protocol.Context $key) $[($names : $types)]* : $ty := $body)
    return (decl,.localStep n.getId ret.isSome)
  let abi := entry s n
  let decl ← `(def $n:ident ($ctx : Protocol.Context $key) $[($names : $types)]* : Protocol.Answer $key :=
    let result := $body
    Protocol.answer $abi result.1 result.2 (by rfl))
  let ep ← `(Protocol.endpoint $abi $(Syntax.mkStrLit kind) $(mkStr n.getId) [$labels,*]
    (fun $ctx $load => $n $ctx $inputs*) (by exact ⟨rfl,rfl⟩))
  return (decl,.route ep)

macro_rules
| `(contract $c:ident implements $api:ident {
      entity $obj:ident(owner: address) { $[$fs:ident : Nat]* }
      $[relation $pairs:ident ($left:ident, $right:ident) : Nat]*
      $consts:mathConst*
      invariant sum($path:ident) = $total:ident
      $[constructor() { $init:clause* }]?
      $members:memberSpec* }) => do
  let mut s : Scope := {obj, api, fields := fs.map (·.getId), pairs := pairs.map (·.getId)}
  for t in left ++ right do
    if t.getId != obj.getId then Macro.throwErrorAt t "expected the declared entity"
  let f := Name.mkSimple path.getId.getString!
  unless path.getId.getPrefix == obj.getId && s.fields.contains f do
    Macro.throwErrorAt path "unknown aggregate field"
  let ft ← fs.mapM fun _ => `($obj → $key)
  let pt ← pairs.mapM fun _ => `($obj → $obj → $key)
  let mut cmds : Array Command := #[← `(namespace $c),
    ← `(abbrev $obj := Protocol.Ref), ← `(def $zeroId : $obj := ⟨0⟩),
    ← `(inductive $key:ident where
         $[| $fs:ident : $ft]*
         $[| $pairs:ident : $pt]*
         deriving DecidableEq)]
  for v in consts do
    let `(mathConst| const $n:ident = $value:term) := v | Macro.throwUnsupported
    s ← bindName s n
    cmds := cmds.push (← `(def $n:ident : Nat := $value))
  let inv := mkIdent `invariantHolds
  cmds := cmds.push (← `(def $inv (domain : List Nat) (read : $key → Nat) : Prop :=
    (domain.map fun i => read ($(cell f) ⟨i⟩)).sum = $total))
  let mut routes : Array Term := #[]
  for m in members do
    let (cmd,binding) ← member s m
    cmds := cmds.push cmd
    match binding with
    | .route ep => routes := routes.push ep
    | .localStep n returnsNat =>
      s := {s with transitions := s.transitions.push n}
      if returnsNat then s := {s with returning := s.returning.push n}
  let ctor := mkIdent `creation
  let initPred := mkIdent `initializes
  cmds := cmds.push (← `(def $ctor (sender : Nat) : Protocol.Answer $key :=
    let $ctx : Protocol.Context $key := Protocol.initialContext sender
    ⟨$(← block s (init.getD #[]).toList), .unit⟩))
  cmds := cmds.push (← `(def $initPred (sender : Nat) (domain : List Nat) (read : $key → Nat) : Prop :=
    ($ctor sender).initializes ($inv domain) read))
  let exportsId := mkIdent `endpoints
  let checkId := mkIdent `completeABI
  let creationABI := mkIdent (api.getId ++ `creationABI)
  let ctorProof := mkIdent `constructorABI
  cmds := cmds.push (← `(theorem $ctorProof : $creationABI = ["nonpayable"] := rfl))
  let apiList := mkIdent (api.getId ++ `functions)
  cmds := cmds.push (← `(def $exportsId : List (Protocol.Endpoint $key) := [$routes,*]))
  cmds := cmds.push (← `(theorem $checkId : Protocol.complete $apiList $exportsId = true :=
     by decide +kernel))
  cmds := cmds.push (← `(end $c))
  return mkNullNode (cmds.map (·.raw))

end Protocol.Syntax
