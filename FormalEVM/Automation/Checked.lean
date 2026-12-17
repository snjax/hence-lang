import Lean.Elab.Tactic.ElabTerm
import FormalEVM.DSL.Checked

/-! Reduce successful paths of multiple partial Nat programs to arithmetic
    constraints. Calls shared by different paths need not be unfolded. -/
namespace FormalEVM.Automation.Checked

theorem choice {α : Type} {p : Prop} [Decidable p] {x y : Option α} {a : α} :
    (if p then x else y) = some a ↔ (p ∧ x = some a) ∨ (¬p ∧ y = some a) := by
  split <;> simp_all

theorem guarded {α : Type} {p : Prop} [Decidable p] {x y : α} :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  split <;> simp_all

theorem failed {α : Type} {p : Prop} [Decidable p] {x y : α} :
    (if p then none else some x) = some y ↔ ¬p ∧ x = y := by
  split <;> simp_all

open Lean Elab Tactic

elab "checked_unwrap " h:ident : tactic => withMainContext do
  let t ← Lean.instantiateMVars (← (← getFVarId h).getType)
  unless t.isAppOfArity ``Exists 2 do throwError "path has no remaining binds"
  evalTactic (← `(tactic| obtain ⟨_, _, $h:ident⟩ := $h))

macro "checked_paths " paths:ident+ " using " "[" defs:ident,* "]" : tactic => do
  let defs := defs.getElems
  `(tactic|
  (simp only [$[$defs:ident],*, Bool.false_eq_true, ↓reduceIte, bind_assoc, bind, Option.bind_eq_some_iff,
      choice, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at $[$paths]*
   $[all_goals repeat checked_unwrap $paths:ident]*
   all_goals try simp_all only [Option.some.injEq, Prod.mk.injEq]
   all_goals try simp only [DSL.Checked.add, DSL.Checked.sub, DSL.Checked.mul, DSL.Checked.div,
     guarded, failed, and_assoc, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right', $[$defs:ident],*] at *))

/-- Follow straight-line numeric helpers in the same namespace. Keep
    structured inputs and calls into other models opaque. -/
private def numericHelpers (roots : Array Name) : MetaM (Array Ident) := do
  let mut work := roots
  let mut names := roots
  for _ in [:8] do
    if work.isEmpty then break
    let mut more := #[]
    for n in work do
      let some (.defnInfo info) := (← getEnv).find? n | continue
      for child in info.value.getUsedConstants do
        if child.getPrefix != n.getPrefix || names.contains child then continue
        let some (.defnInfo fn) := (← getEnv).find? child | continue
        let simple ← Meta.forallTelescope fn.type fun args result => do
          for arg in args do
            unless (← Meta.inferType arg).isConstOf ``Nat do return false
          return result.isConstOf ``Nat ||
            (result.isAppOfArity ``Option 1 && result.appArg!.isConstOf ``Nat)
        if !simple || fn.value.getUsedConstants.contains child then continue
        names := names.push child
        more := more.push child
    work := more
  return names.map (fun n => mkIdent (Name.append `_root_ n))

elab "checked_relation" : tactic => do
  let (args, goal) ← (← getMainGoal).intros
  replaceMainGoal [goal]
  goal.withContext do
    let mut paths := #[]
    let mut roots := #[]
    for id in args do
      let t ← instantiateMVars (← id.getType)
      unless t.isAppOfArity ``Eq 3 && t.appArg!.isAppOfArity ``Option.some 2 do continue
      let some f := t.appFn!.appArg!.getAppFn.constName? | continue
      paths := paths.push (mkIdent (← id.getUserName))
      if !roots.contains f then roots := roots.push f
    if paths.isEmpty then throwError "expected at least one successful call (f ... = some value)"
    let defs ← numericHelpers roots
    evalTactic (← `(tactic| checked_paths $[$paths:ident]* using [$[$defs:ident],*]))

end FormalEVM.Automation.Checked
