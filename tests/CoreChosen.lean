import Hence.Core.Exec.Chosen

/-! Which unknowns of a path get a number before its goals are proved, and which numbers answer a choice first. -/
namespace Hence.Core.Verify.Tests
open Lean Meta Elab Tactic

/-- The unknown `x` gets exactly these numbers, and no other unknown gets any. `computed` names the words of the path. -/
elab "chooses" ns:(ppSpace num)* " computed" cs:(ppSpace colGt ident)* : tactic => withMainContext do
  let mut facts := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do if ← isProp d.type then facts := facts.push (← instantiateMVars d.type)
  let computed ← cs.mapM fun c => return Expr.fvar (← getFVarId c)
  let got ← (chosen facts computed.contains).mapM fun (x,n) => return ((← x.fvarId!.getUserName),(Core.Tactic.lit? n).getD 0)
  let want := ns.map fun n => (`x,n.getNat)
  unless got == want do throwError "chosen: {got}"
  (← getMainGoal).assign (mkConst ``True.intro)

variable (x a b c d w1 w2 w3 w4 : Nat)

-- A solver makes the path long, and four operations select a value by `x`.
example (_ : Math.Top (fun n => n*n ≤ a) b)
    (_ : w1 = (if x = 0 then 1 else 0) * (a ^^^ b) % 2^256) (_ : w2 = (if x = 1 then 1 else 0) * (a ^^^ c) % 2^256)
    (_ : w3 = if 0 = x then a else c) (_ : w4 = (a*if x = 2 then 1 else 0) % 2^256) : True := by chooses 0 1 2 computed w1 w2 w3 w4
-- Three facts are too few: the cases would cost more than they save.
example (_ : Math.Top (fun n => n*n ≤ a) b)
    (_ : w1 = (if x = 0 then 1 else 0) * (a ^^^ b) % 2^256) (_ : w2 = (if x = 1 then 1 else 0) * (a ^^^ c) % 2^256)
    (_ : w3 = if 0 = x then a else c) : True := by chooses computed w1 w2 w3
-- Several choices in one fact count once.
example (_ : Math.Top (fun n => n*n ≤ a) b)
    (_ : w1 = (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) + (if x = 2 then 1 else 0) + if x = 3 then 1 else 0) :
    True := by chooses computed w1
-- A short path needs no cases.
example (_ : w1 = (if x = 0 then 1 else 0) * (a ^^^ b) % 2^256) (_ : w2 = (if x = 1 then 1 else 0) * (a ^^^ c) % 2^256)
    (_ : w3 = if 0 = x then a else c) (_ : w4 = (a*if x = 2 then 1 else 0) % 2^256) : True := by chooses computed w1 w2 w3 w4
-- An unknown that is compared with five numbers would make too many cases.
example (_ : Math.Top (fun n => n*n ≤ a) b)
    (_ : w1 = (if x = 0 then 1 else 0) * (a ^^^ b) % 2^256) (_ : w2 = (if x = 1 then 1 else 0) * (a ^^^ c) % 2^256)
    (_ : w3 = if x = 2 then a else c) (_ : w4 = if x = 3 then a else if x = 4 then b else c) : True := by
  chooses computed w1 w2 w3 w4
-- A word that the path computes keeps its operation.
example (_ : Math.Top (fun n => n*n ≤ a) b) (_ : x = a % 3)
    (_ : w1 = (if x = 0 then 1 else 0) * (a ^^^ b) % 2^256) (_ : w2 = (if x = 1 then 1 else 0) * (a ^^^ c) % 2^256)
    (_ : w3 = if 0 = x then a else c) (_ : w4 = (a*if x = 2 then 1 else 0) % 2^256) : True := by chooses computed x w1 w2 w3 w4
-- A comparison with another unknown is no choice between numbers.
example (_ : Math.Top (fun n => n*n ≤ a) b)
    (_ : w1 = if x = d then a else c) (_ : w2 = if x = d then b else c) (_ : w3 = if x = d then c else a)
    (_ : w4 = if x < 2 then a else c) (_ : c = if x = d then 1 else 0) : True := by chooses computed w1 w2 w3 w4 c

/-- The numbers for the least `n` with `P n` come in this order, those behind the bar hardly answer it. `picked` have
answered other choices before. -/
elab "answers" ns:(ppSpace colGt ident)* " | " os:(ppSpace colGt ident)* " picked" ps:(ppSpace colGt ident)* " for " P:term :
    tactic => withMainContext do
  let next := fun (x : TSyntax `ident) => return mkNatAdd (.fvar (← getFVarId x)) (mkNatLit 1)
  let P ← instantiateMVars (← elabTerm P none)
  let (new,known) ← solutions (← getMainGoal) P false (← ps.mapM next)
  unless new == (← ns.mapM next) && known == (← os.mapM next) do throwError "the order is {new}, {known}"
  (← getMainGoal).assign (mkConst ``True.intro)

section
variable (p q r x y z d : Nat) (first : Math.Top (fun n => n*n ≤ p) x) (second : Math.Top (fun n => n*n ≤ q) y)
  (third : Math.Top (fun n => n*n ≤ r) z)
include first second third

-- In the order of the path, as long as nothing else is known.
example : True := by answers x y z | picked for fun n : Nat => p < n*n
-- Two equations of the same form: the root of the first one comes after the others for the second.
example : True := by answers y z | x picked x for fun n : Nat => q < n*n
example : True := by answers z | x y picked x y for fun n : Nat => r < n*n
-- The code gave up before the solver of the last equation. No number is left for it.
example : True := by answers | x y z picked x y z for fun n : Nat => r+1 < n*n
-- What the condition is computed from is not its answer, neither directly nor through another number.
example : True := by answers y z | x picked for fun n : Nat => x+1 < n*n
example (_ : d = 3*y + 1) : True := by answers x z | y picked for fun n : Nat => d < n*n
example (_ : d = 3*y + 1) : True := by answers z | x y picked x y for fun n : Nat => d < n*n
end

end Hence.Core.Verify.Tests
