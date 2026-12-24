import Hence.Core.Tactic.Model

/-!
The law of a solver's loop is a conjunction: bounds of the coefficients, then what the search has found. The
rules for searches expect the second part alone, and it needs the first one: a number that is too large to be a
solution is found from the sizes of the coefficients.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- The members of a conjunction, from left to right. -/
partial def members (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then members (e.getArg! 0) ++ members (e.getArg! 1) else [e]

/-- The law of a solver. The part of the search comes last. -/
def ofSolver (law : Expr) : Bool :=
  let last := (members law).getLast!
  last.isAppOf ``Math.Top || isLoopLaw last

/-- A goal `law ∧ rest` without the members of the law that the context has. The last one always stays. -/
def withoutKnown (g : MVarId) : MetaM MVarId := g.withContext do
  let_expr And law rest := ← instantiateMVars (← g.getType) | return g
  let all := members law
  let same ← all.dropLast.mapM fun p => withReducible <| findLocalDeclWithType? p
  let known : List (Option Expr) := same.map (·.map mkFVar) ++ [none]
  let left := (all.zip known).filterMap fun (p,h) => if h.isNone then some p else none
  if left.length = all.length then return g
  let first :: more := left | return g
  let new ← mkFreshExprSyntheticOpaqueMVar (mkAnd (more.foldl mkAnd first) rest) (← g.getTag)
  -- the proofs of the members that are left, from the nested pairs
  let mut proof ← mkAppM ``And.left #[new]
  let mut proofs := []
  for _ in more do
    proofs := (← mkAppM ``And.right #[proof]) :: proofs
    proof ← mkAppM ``And.left #[proof]
  proofs := proof :: proofs
  let rec build (e : Expr) (ps : List (Option Expr)) (qs : List Expr) : MetaM (Expr × List (Option Expr) × List Expr) := do
    match e with
    | .app (.app (.const ``And _) a) b =>
      let (x,ps,qs) ← build a ps qs
      let (y,ps,qs) ← build b ps qs
      return (← mkAppM ``And.intro #[x,y],ps,qs)
    | _ => match ps,qs with
      | some h :: ps,qs => return (h,ps,qs)
      | none :: ps,q :: qs => return (q,ps,qs)
      | _,_ => throwError "the parts of a law"
  let (whole,_,_) ← build law known proofs
  g.assign (← mkAppM ``And.intro #[whole,← mkAppM ``And.right #[new]])
  return new.mvarId!

end Hence.Core.Tactic
