import Hence.Core.Theory.Import
import Hence.Core.Theory.Lives

/-!
`true` and `false` are the numbers 1 and 0 in a statement, since a field of type `bool` holds a number. Next to an amount
the same word would be a mistake that nobody sees: `h.now.total = true` would say that the total is 1. Here it is an error.
-/
namespace Hence.Core.Theory
open Lean Elab Command Meta

private partial def bare (stx : Syntax) : Syntax := if stx.isOfKind ``Parser.Term.paren then bare stx[1] else stx

/-- One of the two words, which the source would only write next to a truth value. -/
private def word? (stx : Syntax) : Option String := match bare stx with
  | .ident _ _ n _ => if n == `true || n == ``Bool.true then some "true" else if n == `false || n == ``Bool.false then some "false" else none
  | _ => none

/-- The field `f` of the state of an imported source, by its table. -/
private unsafe def tableUnsafe (n : Name) : MetaM (Option Spec.Table) := do
  let .str (.str root "State") f := n | return none
  let spec := root ++ `spec
  unless ((← getEnv).find? spec).any (·.type.isConstOf ``Core.Spec) do return none
  let p ← evalConst Core.Spec spec
  return p.tables.find? fun t => fieldName t.name == .mkSimple f
@[implemented_by tableUnsafe] private opaque table? (n : Name) : MetaM (Option Spec.Table)

private def called : Spec.Ty → String
  | .bool => "a bool" | .address => "an address" | .word 256 => "a uint256" | .uint => "a UInt" | .word n => s!"a uint{n}"
  | .index _ => "a value of an enumeration" | .bytes32 => "a bytes32" | .text _ => "a string"

/-- What `e` is, if it certainly is no truth value. A variable can be one. -/
private def amount? (e : Expr) : MetaM (Option String) := do
  let e ← instantiateMVars e
  let some n := e.consumeMData.getAppFn.constName? | return none
  if let some t ← table? n then return if t.value == .bool then none else some s!"is {called t.value}"
  if (`Hence).isPrefixOf n || [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,``HMod.hMod,``HPow.hPow,``OfNat.ofNat,``List.length].contains n then
    return some "is a number"
  return none

/-- The two sides of a comparison of numbers. -/
private def sides? (e : Expr) : Option (Expr × Expr) := match e.consumeMData.getAppFnArgs with
  | (``Eq,#[.const ``Nat _,a,b]) | (``Ne,#[.const ``Nat _,a,b]) => some (a,b)
  | (``LE.le,#[.const ``Nat _,_,a,b]) | (``LT.lt,#[.const ``Nat _,_,a,b]) | (``GE.ge,#[.const ``Nat _,_,a,b]) | (``GT.gt,#[.const ``Nat _,_,a,b]) => some (a,b)
  | _ => none

/-- Where such a word stands for a number, and what is wrong with it. -/
private def wrong (stx : Syntax) (e : Expr) : MetaM (List (Syntax × String)) := do
  let e ← instantiateMVars e
  let mut found := []
  if stx.getNumArgs == 3 then if let some (a,b) := sides? e then
    for (word,other) in [(stx[2],a),(stx[0],b)] do
      if let some w := word? word then if let some is_ ← amount? other then
        found := (word,s!"{← ppExpr other} {is_}, so it cannot be compared with {w}") :: found
  if stx.isOfKind ``Parser.Term.app then if let some n := e.getAppFn.constName? then if let some t ← table? n then
    for (arg,ty) in stx[1].getArgs.toList.drop (stx[1].getNumArgs - t.keys.length) |>.zip t.keys do
      if let some w := word? arg then unless ty == .bool do found := (arg,s!"{t.name} has {called ty} as its key, so it cannot be {w}") :: found
  return found

/-- Runs after each command, and sees a statement as it was written. -/
def truthLinter : Linter where run := fun _ => do
  let mut seen : List String.Pos.Raw := []
  for t in ← getInfoTrees do
    let found := t.foldInfo (init := []) fun ci i found => match i with | .ofTermInfo ti => (ci,ti) :: found | _ => found
    for (ci,ti) in found do
      if ti.isBinder || (ti.stx.find? fun x => (word? x).isSome).isNone then continue
      let bad ← try ci.runMetaM ti.lctx (wrong ti.stx ti.expr) catch _ => pure []
      for (at_,why) in bad do
        let some pos := at_.getPos? | continue
        if seen.contains pos then continue
        seen := pos :: seen
        logErrorAt at_ (.tagged `hence.truth m!"{why}")

initialize addLinter truthLinter

end Hence.Core.Theory
