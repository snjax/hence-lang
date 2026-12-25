import Hence.Core.Tactic.Optima
import Hence.Core.Tactic.Canonical

/-!
What a vault pays out is computed from the share `G = N/D`: less a fee, or a part of it. The price must not fall,
`(A+1)*(S-u+1) ≤ (A-Z+1)*(S+1)`, and of the payout `Z` this needs only `Z ≤ G`. Together both are too much for one
question: the products of the price take the place of those that bound the payout. So the payout gets its bound first,
from the facts about `G` as any number, and then the price is proved for any payout with this bound.
-/
namespace Hence.Core.Tactic
open Lean Meta

theorem share_of_share {N D M k : Nat} (h : M = k*D) : N/M*k ≤ N/D := by
  rw [h,Nat.mul_comm k D,← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self ..

/-- `X - Z` in a sum that is multiplied by `D`: the difference and `D`. -/
private partial def underPrice (e : Expr) (out : Array (Expr × Expr × Expr) := #[]) : Array (Expr × Expr × Expr) := Id.run do
  let rec summands (e : Expr) (out : Array Expr) : Array Expr :=
    match bin? e ``HAdd.hAdd with | some (a,b) => summands b (summands a out) | none => out.push e
  let rec factors (e : Expr) (out : Array Expr) : Array Expr :=
    match bin? e ``HMul.hMul with | some (a,b) => factors b (factors a out) | none => out.push e
  let mut out := out
  for s in summands e #[] do
    let fs := factors s #[]
    if fs.size < 2 || fs.size > 4 then continue
    for (f,i) in fs.zipIdx do
      for d in summands f #[] do
        let some (X,Z) := bin? d ``HSub.hSub | continue
        for (D,j) in fs.zipIdx do
          if i != j && (lit? D).isNone then out := out.push (X,Z,D)
  return out

/-- `k` with a proof of `M = k*D`. -/
private def multiple? (M D : Expr) : MetaM (Option (Nat × Expr)) := do
  let ((p,q),_) ← (do return ((← Mono.reify M).norm,(← Mono.reify D).norm) : Mono.R _).run #[]
  let (some (m,_),some (n,_)) := (p.head?,q.head?) | return none
  let k := if n = 0 then 0 else m/n
  if k = 0 then return none
  return (← Mono.equal? M (mkNatMul (mkNatLit k) D)).map (k,·)

/-- Proves `∀ terms, facts → goal`, with a new name for each of the terms, and applies it to them. -/
private def forAny (attempt : MVarId → M Bool) (terms facts : Array Expr) (goal : Expr) : M (Option Expr) := do
  let types ← facts.mapM fun f => do instantiateMVars (← inferType f)
  let names ← terms.mapM fun _ => return mkFVar (← mkFreshFVarId)
  let all := types.foldr (fun p t => .forallE `h p t .default) goal
  let body := (all.replace fun e => (terms.findIdx? (· == e)).map (names[·]!)).abstract names
  let m ← mkFreshExprSyntheticOpaqueMVar (terms.foldr (fun _ t => .forallE `n Nat.mkType t .default) body)
  unless ← attempt m.mvarId! do return none
  return some (mkAppN (← instantiateMVars m) (terms ++ facts))

/-- The share `G` of which `Z` is a part, a quotient by `D`, with what `Z ≤ G` can be proved from: the terms that may be any
number, `G` first, and the facts about them. -/
private def shareIn? (Z D : Expr) : M (Option (Array Expr × Array Expr)) := do
  let mut shares : Array (Expr × Expr × Nat × Expr) := #[]
  for q in (heads (fun e => (bin? e ``HDiv.hDiv).any (lit? ·.2 |>.isNone)) Z).toArray do
    let some (N,M) := bin? q ``HDiv.hDiv | continue
    if shares.any (·.2.1 != N) then continue
    let some (k,h) ← multiple? M D | continue
    shares := shares.push (q,N,k,h)
  let some (_,N,_) := shares[0]? | return none
  let G := ((shares.find? (·.2.2.1 = 1)).map (·.1)).getD (mkNatDiv N D)
  if G == Z then return some (#[G],#[])
  let some (_,D') := bin? G ``HDiv.hDiv | return none
  let mut terms := #[G]
  let mut facts := #[]
  for (q,_,_) in shares do
    if q == G then continue
    let some (_,M) := bin? q ``HDiv.hDiv | continue
    let some (k,h) ← multiple? M D' | continue
    terms := terms.push q
    facts := facts.push (mkAppN (mkConst ``share_of_share) #[N,D',M,mkNatLit k,h])
  for f in (← get).facts do
    if facts.size < 12 && ((← instantiateMVars (← inferType f)).find? terms.contains).isSome then facts := facts.push f
  return some (terms,facts)

/-- Closes a comparison of prices by a bound of what was paid. -/
def payout (g : MVarId) (t : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let some (a,b) := rel? t ``LE.le | return false
  let mut seen : ExprSet := {}
  for (X,Z,D) in underPrice b (underPrice a) do
    if seen.contains Z then continue
    let some (terms,facts) ← shareIn? Z D | continue
    seen := seen.insert Z
    if terms[0]! == Z then continue
    let some h ← Verify.stage "payout" <| forAny attempt terms facts (mkNatLE Z terms[0]!) | continue
    let more := (← linear (mkNatLE Z X)).toArray
    let some p ← Verify.stage "price of a payout" <| forAny attempt #[Z] (#[h] ++ more) t | continue
    g.assign p
    return true
  return false

/-- A share from which `e` subtracts something. -/
private partial def lessened (e : Expr) (inside := false) : Option Expr :=
  if let some (a,_) := bin? e ``HSub.hSub then lessened a true
  else if let some (a,b) := bin? e ``HAdd.hAdd then lessened a inside <|> lessened b inside
  else if inside && (bin? e ``HDiv.hDiv).any (lit? ·.2 |>.isNone) then some e else none

/-- Closes `Z ≤ A` for a payout `Z`, a share less its fees, if the share itself is at most `A`. Both together are too much
for one question here as well: the share is at most the assets because of its factors, and the payout is at most the share
whatever that is. -/
def coveredPayout (g : MVarId) (t : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let some (Z,A) := rel? t ``LE.le | return false
  let some G := lessened Z | return false
  if (A.find? (· == G)).isSome then return false
  let some (_,D) := bin? G ``HDiv.hDiv | return false
  let some (terms,facts) ← shareIn? Z D | return false
  let G := terms[0]!
  if G == Z then return false
  let least ← mkFreshExprSyntheticOpaqueMVar (mkNatLE G A)
  unless ← Verify.stage "share of a payout" <| attempt least.mvarId! do return false
  let some h ← Verify.stage "payout" <| forAny attempt terms facts (mkNatLE Z G) | return false
  g.assign (mkAppN (mkConst ``Nat.le_trans) #[Z,G,A,h,← instantiateMVars least])
  return true

end Hence.Core.Tactic
