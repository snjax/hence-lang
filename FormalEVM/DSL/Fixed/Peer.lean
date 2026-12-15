import FormalEVM.DSL.Fixed.Read
import FormalEVM.DSL.Fixed.Send

/-! Declared external methods. Each declaration is ordinary ABI data.
Elaboration leaves a closed signature and symbolic argument values in the DSL. -/
namespace FormalEVM.DSL.Fixed.Peer
open Lean Meta Elab
open scoped FormalEVM.DSL.Fixed

declare_syntax_cat peerEntry
scoped syntax "external" ident "(" wireTy,* ")" ":" &"bool" : peerEntry
scoped syntax "view" ident "(" wireTy,* ")" ":" &"uint256" : peerEntry
scoped syntax "interface" ident "{" peerEntry+ "}" : command

private def declaration (id : Ident) (ts : Array (TSyntax `wireTy)) (isView : Bool) :
    MacroM Command := do
  let name := Syntax.mkStrLit id.getId.toString
  let fields ← ts.mapM fun t => do
    match t with
    | `(wireTy| $ty:ident) =>
      unless ty.getId == `address || ty.getId == `uint256 do
        Macro.throwErrorAt ty "expected address or uint256"
    | _ => Macro.throwErrorAt t "expected a scalar input"
    abiField ⟨t⟩
  let out ← if isView then `(Atom.uint) else `(Atom.bool)
  let flag ← if isView then `(true) else `(false)
  `(def $id : Header := ⟨$name, [$fields,*], [.scalar $out], $flag⟩)

macro_rules
  | `(command| interface $ns:ident { $methods:peerEntry* }) => do
    let mut cmds := #[(← `(namespace $ns)).raw]
    for m in methods do
      let cmd ← match m with
        | `(peerEntry| external $id:ident ($ts:wireTy,*) : bool) => declaration id ts.getElems false
        | `(peerEntry| view $id:ident ($ts:wireTy,*) : uint256) => declaration id ts.getElems true
        | _ => Macro.throwUnsupported
      cmds := cmds.push cmd.raw
    return mkNullNode (cmds.push (← `(end $ns)).raw)

scoped syntax "requireTrue" term:arg ident "(" term,* ")" : term
scoped syntax "readFrom" term:arg ident "(" term,* ")" : term

private def invoke (target : Term) (method : Ident) (args : Array Term) (isView : Bool) :
    Term.TermElabM Expr := do
  let decl ← Term.elabTermEnsuringType method (mkConst ``Header)
  let some name := decl.consumeMData.constName? | throwErrorAt method "expected an ABI declaration"
  let some (.defnInfo defn) := (← getEnv).find? name | throwErrorAt method "expected a defined ABI method"
  let header ← whnf defn.value
  unless header.isAppOfArity ``Header.mk 4 do throwErrorAt method "expected a static ABI declaration"
  let #[label, fields, outputs, flag] := header.getAppArgs | unreachable!
  let out ← mkAppM ``Field.scalar #[mkConst (if isView then ``Atom.uint else ``Atom.bool)]
  unless (← isDefEq flag (toExpr isView)) && (← isDefEq outputs (← mkListLit (mkConst ``Field) [out])) do
    if isView then throwErrorAt method "readFrom expects a view returning uint256"
    else throwErrorAt method "requireTrue expects an external method returning bool"
  let arity ← mkAppM ``List.length #[fields]
  unless ← isDefEq arity (toExpr args.size) do
    throwErrorAt method "expected {← whnf arity} arguments, got {args.size}"
  let addr ← Term.elabTermEnsuringType target (mkConst ``Nat)
  let vals ← args.mapM fun arg => Term.elabTermEnsuringType arg (mkConst ``Nat)
  let words ← mkListLit (mkConst ``Nat) vals.toList
  if isView then mkAppM ``readWord #[addr,label,words,fields]
  else mkAppM ``send #[← mkAppM ``Request.mk #[addr,header,words]]

elab_rules : term
  | `(requireTrue $target:term $method:ident ($args:term,*)) => invoke target method args.getElems false
  | `(readFrom $target:term $method:ident ($args:term,*)) => invoke target method args.getElems true

end FormalEVM.DSL.Fixed.Peer
