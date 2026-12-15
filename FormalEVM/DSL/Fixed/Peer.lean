import FormalEVM.DSL.Fixed.Send
import FormalEVM.DSL.Fixed.Syntax

/-! Typed declarations for external actions returning a strict boolean.
The declaration is ordinary data. Inlining its value at the call site
gives the checker a closed signature and keeps the arguments symbolic. -/
namespace FormalEVM.DSL.Fixed.Peer
open Lean Meta Elab
open scoped FormalEVM.DSL.Fixed

declare_syntax_cat peerWrite
scoped syntax "external" ident "(" wireTy,* ")" ":" &"bool" : peerWrite
scoped syntax "interface" ident "{" peerWrite+ "}" : command

macro_rules
  | `(command| interface $ns:ident { $methods:peerWrite* }) => do
    let mut cmds := #[(← `(namespace $ns)).raw]
    for m in methods do
      let `(peerWrite| external $id:ident ($ts:wireTy,*) : bool) := m | Macro.throwUnsupported
      let name := Syntax.mkStrLit id.getId.toString
      let fields ← ts.getElems.mapM fun t => do
        match t with
        | `(wireTy| $ty:ident) =>
          unless ty.getId == `address || ty.getId == `uint256 do
            Macro.throwErrorAt ty "expected address or uint256"
        | _ => Macro.throwErrorAt t "expected a scalar input"
        abiField ⟨t⟩
      cmds := cmds.push (← `(def $id : Header :=
        ⟨$name, [$fields,*], [.scalar .bool], false⟩)).raw
    return mkNullNode (cmds.push (← `(end $ns)).raw)

scoped syntax "requireTrue" term:arg ident "(" term,* ")" : term

elab_rules : term
  | `(requireTrue $target:term $method:ident ($args:term,*)) => do
    let decl ← Term.elabTermEnsuringType method (mkConst ``Header)
    let some name := decl.consumeMData.constName? | throwErrorAt method "expected an ABI declaration"
    let some (.defnInfo defn) := (← getEnv).find? name | throwErrorAt method "expected a defined ABI method"
    let header := defn.value
    let addr ← Term.elabTermEnsuringType target (mkConst ``Nat)
    let vals ← args.getElems.mapM fun arg => Term.elabTermEnsuringType arg (mkConst ``Nat)
    let words ← mkListLit (mkConst ``Nat) vals.toList
    let req ← mkAppM ``Request.mk #[addr,header,words]
    mkAppM ``send #[req]

end FormalEVM.DSL.Fixed.Peer
