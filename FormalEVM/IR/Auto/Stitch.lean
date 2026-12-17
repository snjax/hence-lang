import Lean
import FormalEVM.IR.Bounded

/- Compose already verified basic blocks, keeping the machine and gas
   preconditions in the proof term. The index is only a search hint. -/
namespace FormalEVM.IR.ReachedFrom
open EVM

/-- SSTORE to the slot of the immediately preceding SLOAD. The path still
contains the exact price and the stipend guard. Only its upper bound changes. -/
theorem storeTouched {origin : Frame} {c : Bytes} {i : Input} {e : Storage.Env}
    {s t : Storage.State} {cap pc k v : Nat} {xs : List Nat} {m : Bytes}
    (p : ReachedFrom origin c i e s cap ⟨pc,k::v::xs,m⟩ (t.touch k))
    (op : (c[pc]?.getD 0).toNat = 0x55) (ok : e.static = false) (lim : xs.length ≤ 1024) :
    ReachedFrom origin c i e s (cap+20000) ⟨pc+1,xs,m⟩ ((t.touch k).store e k v) :=
  p.trans (Storage.writeStep op ok lim) (Nat.max_le.mpr ⟨by decide,Storage.writeTouched _ _ _ _⟩)

end FormalEVM.IR.ReachedFrom

namespace FormalEVM.IR.Auto.Stitch
open Lean Meta Elab Tactic

private abbrev Index := Std.HashMap Nat (Array Name)

private def index (mods : Array Ident) : MetaM Index := do
  let env ← getEnv
  let mut paths : Index := {}
  for m in mods do
    let some id := env.getModuleIdx? m.getId.eraseMacroScopes
      | throwErrorAt m "import the block module before stitching"
    for c in env.header.moduleData[id.toNat]!.constants do
      let tp := c.type.getForallBody
      unless tp.isAppOfArity ``EVM.Storage.Plain 8 do continue
      let fr := tp.getAppArgs[3]!
      unless fr.isAppOfArity ``EVM.Frame.mk 3 do continue
      let pc := fr.getAppArgs[0]!
      if pc.hasLooseBVars then continue
      if let some off ← getNatValue? pc then
        paths := paths.insert off ((paths.getD off #[]).push c.name)
  return paths

private def extend (h : FVarId) (tp : Expr) (rule : Name) : TacticM Unit := do
  let f ← mkConstWithFreshMVarLevels rule
  let (xs,_,result) ← forallMetaTelescope (← inferType f)
  let plain := tp.isAppOf ``EVM.Storage.Plain
  let keys := if plain then #[0,1,2,6,7] else #[1,2,3,6,7]
  for key in keys, arg in result.getAppArgs do
    unless ← isDefEq arg tp.getAppArgs[key]! do throwError "{rule} does not apply"
  let path ← instantiateMVars (mkAppN f xs)
  if path.hasMVar then throwError "{rule} needs extra inputs"
  let compose := if plain then ``EVM.Storage.join else ``ReachedFrom.fixed
  let next ← mkAppM compose #[mkFVar h, path]
  let (_,g) ← (← getMainGoal).note (← h.getUserName) next
  replaceMainGoal [← g.clear h]

private def opcode (c : EVM.Bytes) (pc : Nat) : Nat := (c[pc]?.getD 0).toNat

private def allGoals (t : TacticM Unit) : TacticM Unit := do
  let mut out := #[]
  for g in ← getUnsolvedGoals do
    setGoals [g]
    t
    out := out ++ (← getUnsolvedGoals).toArray
  setGoals out.toList

private partial def go (paths : Index) (h : Ident) (cuts visited : List Nat) (terminal := false) (firstBranch := false) :
    TacticM Unit := withMainContext do
  let id ← getFVarId h
  let raw := (← instantiateMVars (← id.getType)).consumeMData
  let tp ← if raw.isAppOf ``Reached then unfoldDefinition raw else pure raw
  let plain := tp.isAppOfArity ``EVM.Storage.Plain 8
  unless plain || tp.isAppOfArity ``ReachedFrom 8 do
    throwError "expected IR.ReachedFrom or Storage.Plain, got {tp}"
  let fr ← whnf tp.getAppArgs[6]!
  unless fr.isAppOfArity ``EVM.Frame.mk 3 do throwError "expected a concrete output frame"
  let pc := fr.getAppArgs[0]!
  if pc.isAppOf ``ite then
    evalTactic (← `(tactic| split at $h:ident))
    if !firstBranch then allGoals (go paths h cuts visited terminal)
    return
  let some n ← getNatValue? (← whnf pc)
    | throwError "not a resolved block position: {pc}"
  if n ∈ cuts then return
  if n ∈ visited then throwError "cycle at pc {n}, specify a cut"
  if let some candidates := paths[n]? then
    let mut matched := false
    for rule in candidates do
      let state ← saveState
      try
        extend id tp rule
        matched := true
        break
      catch ex =>
        if candidates.size == 1 then throw ex
        state.restore
    unless matched do throwError "no matching block for pc {n} among {candidates}"
  else
    let code := tp.getAppArgs[if plain then 0 else 1]!
    let op ← whnf (mkApp2 (mkConst ``opcode) code (mkNatLit n))
    match ← getNatValue? op with
    | some 0xf3 | some 0x00 =>
      if terminal then return else throwError "missing verified block at pc {n}"
    | some 0x54 =>
      if plain then
        evalTactic (← `(tactic| have $h := EVM.Storage.join $h (Region.load (by decide +kernel) (by simp))))
      else
        evalTactic (← `(tactic| have $h := ReachedFrom.load $h (by decide +kernel) (by simp)))
      replaceMainGoal [← (← getMainGoal).clear id]
    | some 0x55 =>
      if plain then throwError "SSTORE may require a stipend, switch to ReachedFrom at pc {n}"
      let arm ← `(tactic| first
        | have $h := ReachedFrom.storeTouched $h (by decide +kernel) (by first | assumption | rfl) (by simp)
        | have $h := ReachedFrom.store $h (by decide +kernel) (by first | assumption | rfl) (by simp)
        | have $h := ReachedFrom.staticWrite $h (by decide +kernel) (by first | assumption | rfl))
      try withoutRecover (evalTactic arm)
      catch _ =>
        let expr ← Term.exprToSyntax (← mkAppM ``EVM.Storage.Env.static #[tp.getAppArgs[3]!])
        evalTactic (← `(tactic| cases staticMode : $expr))
        allGoals (evalTactic arm)
      allGoals do
        replaceMainGoal [← (← getMainGoal).clear id]
        let next ← withMainContext do instantiateMVars (← (← getFVarId h).getType)
        if next.consumeMData.isAppOf ``ReachedFrom then go paths h cuts (n :: visited) terminal firstBranch
      return
    | _ => throwError "missing verified block at pc {n}"
  go paths h cuts (n :: visited) terminal firstBranch

/-- Follow verified `Storage.Plain` blocks from imports until a cut.
    Branches split the goal, SLOAD/SSTORE are discharged against the actual
    code, and a static SSTORE produces a rollback proof for every gas supply.
    A Storage.Plain input retains the exact price until a potential SSTORE.
    An unknown block, unproved side condition or loop without a cut fails. -/
elab "stitch_storage " h:ident " using " "[" mods:ident,* "]" " to " "[" cuts:num,* "]" :
    tactic => do
  let paths ← index mods.getElems
  withoutRecover <| focus do go paths h (cuts.getElems.toList.map (·.getNat)) []

/-- Stop after the first checked conditional jump. This exposes both
    alternatives to the caller without encoding their locations in a proof. -/
elab "stitch_storage " h:ident " using " "[" mods:ident,* "]" " branching" :
    tactic => do
  let paths ← index mods.getElems
  withoutRecover <| focus do go paths h [] [] false true

private def stitchUntil (h : Ident) (mods : Array Ident) (cuts : Array Term) (terminals : Bool) :
    TacticM Unit := withMainContext do
  let paths ← index mods
  let mut positions := #[]
  for cut in cuts do
    let pos ← instantiateMVars (← Term.elabTerm cut (some (mkConst ``Nat)))
    let some n ← getNatValue? (← whnf pos)
      | throwErrorAt cut "cannot resolve cut position {pos}"
    positions := positions.push n
  withoutRecover <| focus do go paths h positions.toList [] terminals

/-- Resolve cut points from verified fragment fields, with no duplicated offsets. -/
elab "stitch_storage " h:ident " using " "[" mods:ident,* "]" " until " "[" cuts:term,* "]" :
    tactic => stitchUntil h mods.getElems cuts.getElems false

/-- A local return may be a STOP or a RETURN at different locations on
different branches. Finishing the receipt still requires proving the
instruction, returned memory and gas budget. -/
elab "stitch_storage " h:ident " using " "[" mods:ident,* "]" " returning " "[" cuts:term,* "]" :
    tactic => stitchUntil h mods.getElems cuts.getElems true

end FormalEVM.IR.Auto.Stitch
