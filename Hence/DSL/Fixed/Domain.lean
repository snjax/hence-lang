import Hence.DSL.Fixed.Protocol
import Hence.DSL.Fixed.Transfer
import Hence.DSL.UInt
import Lean.Elab.Tactic.ElabTerm
import Lean.Util.CollectAxioms

namespace Hence.DSL.Fixed
open Lean Meta

-- Recognize the elaborated operation, including direct calls such as Nat.sub.
-- The arity counts implicit parameters before the two operands.
private def partialOp : Name → Option (Name × Nat)
  | ``Nat.sub => some (``Nat.sub, 0)
  | ``Nat.div => some (``Nat.div, 0)
  | ``Nat.mod => some (``Nat.mod, 0)
  | ``Sub.sub => some (``Nat.sub, 2)
  | ``Div.div => some (``Nat.div, 2)
  | ``Mod.mod => some (``Nat.mod, 2)
  | ``HSub.hSub => some (``Nat.sub, 4)
  | ``HDiv.hDiv => some (``Nat.div, 4)
  | ``HMod.hMod => some (``Nat.mod, 4)
  | _ => none

private def arithmeticInstance (name : Name) : Bool :=
  [``instHDiv, ``instHMod, ``instHSub, ``instSubNat, ``Nat.instDiv, ``Nat.instMod].contains name

-- Only audited operations may end the dependency walk. The outer API
-- combinators decode wire words and run their argument, which is itself
-- visited. Checked arithmetic reports failure rather than returning zero.
private def primitive (n : Name) : Bool :=
  [``DSL.Checked.add, ``DSL.Checked.mul, ``DSL.Checked.sub, ``DSL.Checked.div,
   ``DSL.UInt.subExact, ``DSL.UInt.divFloor, ``DSL.UInt.remainder,
   ``finiteDebit, ``transferUnits,
   ``query, ``action, ``ackAction, ``boot, ``requireOr, ``index,
   -- Lean uses these total operations for pattern matching on inductives.
   ``Nat.shiftRight, ``Nat.bitwise].contains n

-- Check the transitive closure, including instances, abbreviations and
-- imported helpers. Only the root may use raw operators: visitArithmetic
-- checks their applications and gives every operand a domain obligation.
private def checkHelpers (root : Lean.Expr) : MetaM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := root.getUsedConstants.toList
  while let name :: rest := todo do
    todo := rest
    if seen.contains name || (partialOp name).isSome || arithmeticInstance name || primitive name then continue
    seen := seen.insert name
    if name == ``Nat.pred || name == ``Nat.modCore then
      throwError "unchecked arithmetic in {name}, use a checked binding"
    match env.find? name with
    | some (.defnInfo decl) =>
      for dep in decl.value.getUsedConstants do
        if (partialOp dep).isSome || arithmeticInstance dep then
          throwError "unchecked arithmetic in {name}, put it directly in the invariant or use checked"
        todo := dep :: todo
    | some (.thmInfo ..) =>
      -- A theorem may discharge a proof argument of UInt.subExact etc.
      -- It cannot turn an axiom or a placeholder into a domain proof.
      for ax in ← collectAxioms name do
        unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
          throwError "unapproved axiom {ax} in Fixed proof {name}"
    | some (.inductInfo ..) | some (.ctorInfo ..) | some (.recInfo ..)
    | some (.quotInfo ..) => continue
    | _ => throwError "cannot inspect Fixed dependency {name}, use a transparent definition"

-- Check both the value and the substituted body of a let. Even an unused
-- expression must be defined. Inspect saturated operations as a unit.
private partial def visitArithmetic (root : Lean.Expr) (check : Lean.Expr → MetaM Unit) :
    MetaM Unit := do
  root.forEach' fun e => do
    if let .letE _ _ value body _ := e then
      visitArithmetic value check
      visitArithmetic (body.instantiate1 value) check
      return false
    let some name := e.getAppFn.constName? | return true
    if arithmeticInstance name then
      throwError "standalone arithmetic instances are not supported in Fixed"
    let some (op, arity) := partialOp name | return true
    unless e.getAppNumArgs == arity + 2 do
      throwError "partial arithmetic operators require both operands in a Fixed contract"
    let fn := e.appFn!.appFn!
    if fn.hasLooseBVars || !(← withReducibleAndInstances <| isDefEqGuarded fn (mkConst op)) then
      throwError "expected standard UInt arithmetic in a Fixed contract"
    let x := e.appFn!.appArg!
    let y := e.appArg!
    visitArithmetic x check
    visitArithmetic y check
    if op == ``Nat.sub then check (mkNatLE y x)
    else check (mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat)
      (mkConst ``instLTNat) (mkRawNatLit 0) y)
    return false

def arithmeticDomains (p : Lean.Expr) : MetaM (Array Lean.Expr) := do
  checkHelpers p
  let guards ← IO.mkRef #[]
  visitArithmetic p fun guard => do
    if guard.hasLooseBVars then
      throwError "partial arithmetic under a binder requires a total reformulation"
    guards.modify (·.push guard)
  guards.get

def checkExecution (result : Lean.Expr) : MetaM Unit := do
  checkHelpers result
  visitArithmetic result fun _ =>
    throwError "unchecked arithmetic in Fixed code, use a checked binding for subtraction or division"

end Hence.DSL.Fixed
