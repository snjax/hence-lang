import Hence.Core.Tactic.Loop

/-!
Numbers of the code that equal a value of the specification.

The specification computes a fee in one formula and the code in many steps. As long as nobody says that both are the
same number, every later question about the fee has to find it out again, and one about several fees at once finds
nothing. So a computed value is compared with the numbers of the code as soon as the specification names it. The
values that satisfy the facts choose the candidates. No proof rests on them.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- Whether finding `t` takes more than a sum: only then it pays to look for the same number. -/
def laborious (t : Expr) : Bool := (t.find? fun e => e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6 ||
  match bin? e ``HMul.hMul with
  | some (a,b) => (lit? a).isNone && (lit? b).isNone
  | none => false).isSome

/-- Those of the numbers `xs` that equal `t` for all known values that satisfy the facts, how many values there
are, and whether `t` is positive in one of them. If it is always zero, the agreement alone means little. -/
def twins (facts : Array Expr) (t : Expr) (xs : Array Expr) : MetaM (Array Expr × Nat × Bool) := do
  let {atoms,..} ← Undecided.known
  let run : M (Array Expr × Nat × Bool) := do
    let p ← Refute.setup facts (mkConst ``False)
    sampled facts p
    let {problem := some p,models,..} ← get | return (#[],0,false)
    if models.isEmpty then return (#[],0,false)
    let some positive ← p.compile (mkNatLT (mkNatLit 0) t) | return (#[],models.size,false)
    let found ← xs.filterM fun x => do
      let some same ← p.compile (mkNatEq t x) | return false
      return models.all (same.run ·)
    return (found,models.size,models.any (positive.run ·))
  run.run' {atoms}

/-- Whether there are values that satisfy the facts, and all of these claims hold for each of them. -/
def always (facts claims : Array Expr) : MetaM Bool := do
  let {atoms,..} ← Undecided.known
  let run : M Bool := do
    sampled facts (← Refute.setup facts (mkConst ``False))
    let {problem := some p,models,..} ← get | return false
    if models.isEmpty then return false
    claims.allM fun claim => do
      let some c ← p.compile claim | return false
      return models.all (c.run ·)
  run.run' {atoms}

/-- Whether a search has found values for some of the facts, but none that satisfy all of them. Later questions use the
same values. -/
def barren (facts : Array Expr) : MetaM Bool := do
  let {atoms,..} ← Undecided.known
  let run : M Bool := do
    sampled facts (← Refute.setup facts (mkConst ``False))
    return (← (← Undecided.store).get).barren
  run.run' {atoms}

/-- Guesses for a bound of a number that is computed from `xs`: the bounds of these, the least one first. A value
between two others has the bound of the greater one, which no calculation with intervals finds. -/
def limits (facts : Array (Expr × Expr)) (xs : Array Expr) : MetaM (Array Nat) := do
  let saved ← saveState
  let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
  let run : M (Array Nat) := do
    let some g ← learnAll g.mvarId! facts | return #[]
    g.withContext do
      let mut out := #[]
      for x in xs do
        if let some (n,_) ← hi x then
          if n < 2^128 && !out.contains n then out := out.push n
      return out.qsort (· < ·)
  let out ← run.run' {}
  saved.restore
  return out

end Hence.Core.Tactic
