import Hence.Core.Tactic.Arith

/-!
Greatest and least numbers with a property.

A number with the property is at most the greatest one. This closes a comparison with an optimum, and it gives
a new fact about every number that is known to have the property. A greatest number exists if the property holds
somewhere and is bounded, a least one if it holds somewhere. The numbers to try stand in the property:
in `x^2 ≤ a` the unknown is at most `a`, and `x^2 ≥ a` holds at `a`.
-/
namespace Hence.Core.Tactic.Optima
open Lean Meta Math

variable {P : Nat → Prop} {x y b : Nat}

theorem max_ge (h : IsMax P y) (p : P x) : x ≤ y := h.2 x p
theorem min_le (h : IsMin P y) (p : P x) : y ≤ x := h.2 x p
theorem max_past (h : IsMax P y) (lt : y < x) (p : P x) : False := Nat.not_le_of_lt lt (h.2 x p)
theorem min_past (h : IsMin P y) (lt : x < y) (p : P x) : False := Nat.not_le_of_lt lt (h.2 x p)
theorem max_some (p : P x) (top : ∀ z, P z → z ≤ b) : ∃ n, IsMax P n := isMax_exists.mpr ⟨⟨x,p⟩,b,top⟩
theorem min_some (p : P x) : ∃ n, IsMin P n := isMin_exists.mpr ⟨x,p⟩

theorem max_next {t : Prop} (h : IsMax P y) (p : ¬t → P (y+1)) : t :=
  Classical.byContradiction fun no => Nat.not_succ_le_self y (h.2 _ (p no))
theorem min_next {t : Prop} (h : IsMin P y) (p : ¬t → 0 < y ∧ P (y-1)) : t :=
  Classical.byContradiction fun no => by have := h.2 _ (p no).2; have := (p no).1; omega

/-- Proves `p`, or says that `attempt` cannot. -/
private def prove? (attempt : MVarId → M Bool) (p : Expr) : M (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  if ← attempt m.mvarId! then return some (← instantiateMVars m) else return none

/-- `a < b` with its proof from the fact `f`, also if this says `a+1 ≤ b`, `6 ≤ b` or `b ≠ 0`. -/
private def less? (p f : Expr) : Option (Expr × Expr × Expr) := do
  if let some (a,b) := rel? p ``LT.lt then return (a,b,f)
  if let some (b,zero) := p.not?.bind eq? then
    guard (lit? zero == some 0)
    return (zero,b,mkApp2 (mkConst ``Nat.pos_of_ne_zero) b f)
  let (a,b) ← rel? p ``LE.le
  if let some n := lit? a then
    guard (0 < n)
    return (mkNatLit (n-1),b,f)
  let (a,one) ← bin? a ``HAdd.hAdd
  guard (lit? one == some 1)
  return (a,b,f)

/-- Closes a comparison with a known optimum, or `False` from one that a fact denies. What remains is the
property of the other number. -/
def compare (g : MVarId) (t : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let s ← get
  for (max,P,y,h) in s.optima do
    let use (x : Expr) (rule : Name) (facts : Array Expr) : M Bool := do
      -- Whether a number has the property can again end in the search for a contradiction. It must not come back here
      -- with the same optimum.
      let all := (← get).optima
      modify fun s => {s with optima := all.filter fun (_,_,z,_) => z != y}
      let p? ← prove? attempt (P.beta #[x])
      modify fun s => {s with optima := all}
      let some p := p? | return false
      g.assign (mkAppN (mkConst rule) (#[P,x,y,h] ++ facts ++ #[p]))
      return true
    if let some (a,b) := rel? t ``LE.le then
      if max && b == y then if ← use a ``max_ge #[] then return true
      if !max && a == y then if ← use b ``min_le #[] then return true
    else if t.isConstOf ``False then
      for f in s.facts do
        let some (a,b,lt) := less? (← instantiateMVars (← inferType f)) f | continue
        if max && a == y then if ← use b ``max_past #[lt] then return true
        if !max && b == y then if ← use a ``min_past #[lt] then return true
      -- a least number that the bounds keep above zero
      if !max then if let some lt ← quickLe (mkNatLit 1) y then if ← use (mkNatLit 0) ``min_past #[lt] then return true
  return false

/-- What the facts say about other numbers with the property of a known optimum: `a ≤ b` with a proof. -/
def passed (normalize : Expr → M Simp.Result) : M (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  for (max,P,y,h) in (← get).optima do
    -- the property in the form of a fact
    let own ← withLocalDeclD `x Nat.mkType fun x => do mkLambdaFVars #[x] (← normalize (P.beta #[x])).expr
    unless own.bindingBody!.hasLooseBVars do continue
    for f in (← get).facts do
      let p ← instantiateMVars (← inferType f)
      if p.getAppFn != own.bindingBody!.getAppFn then continue
      let m ← mkFreshExprMVar (some Nat.mkType)
      unless ← withReducible <| isDefEq (own.beta #[m]) p do continue
      let x ← instantiateMVars m
      if x.hasExprMVar || x == y then continue
      -- a known fact is normalized to `True`
      let r ← normalize (P.beta #[x])
      let has ← if r.expr.isConstOf ``True then mkOfEqTrue (← r.getProof)
        else if r.expr == p then match r.proof? with
          | some e => mkEqMPR e f
          | none => mkExpectedTypeHint f (P.beta #[x])
        else continue
      let (a,b) := if max then (x,y) else (y,x)
      out := out.push (a,b,mkAppN (mkConst (if max then ``max_ge else ``min_le)) #[P,x,y,h,has])
  return out

/-- `∃ n, IsMax P n` or `∃ n, IsMin P n`. The first result says whether it is the greatest. -/
def exists? (t : Expr) : Option (Bool × Expr) :=
  let read : Expr → Option (Bool × Expr)
    | .app (.const ``Math.IsMax _) P => some (true,P)
    | .app (.const ``Math.IsMin _) P => some (false,P)
    | _ => none
  match t with
  | .app (.app (.const ``Exists _) _) (.lam _ _ (.app p (.bvar 0)) _) => if p.hasLooseBVars then none else read p
  | .app (.app (.const ``Exists _) _) p => read p
  | _ => none

/-- Both sides of every comparison in `p`, the smaller one first. -/
private partial def sides (p : Expr) : Array (Expr × Expr) := match p with
  | .app (.app (.const ``And _) a) b => sides a ++ sides b
  | _ => (rel? p ``LE.le <|> rel? p ``LT.lt).toArray

/-- Proves that an optimum exists. -/
def found (g : MVarId) (max : Bool) (P : Expr) (attempt : MVarId → M Bool) : M Bool := g.withContext do
  let zero := mkNatLit 0
  -- without the unknown on that side
  let ends := (sides (P.beta #[zero])).map fun (a,b) => if max then b else a
  let mut some_ := none
  for x in #[zero,mkNatLit 1] ++ (if max then #[] else ends) do
    if let some p ← prove? attempt (P.beta #[x]) then some_ := some (x,p); break
  let some (x,p) := some_ | return false
  if !max then g.assign (mkAppN (mkConst ``min_some) #[P,x,p]); return true
  for b in ends do
    let top ← withLocalDeclD `z Nat.mkType fun z => do mkForallFVars #[z] (← mkArrow (P.beta #[z]) (mkNatLE z b))
    if let some q ← prove? attempt top then
      g.assign (mkAppN (mkConst ``max_some) #[P,x,b,p,q]); return true
  return false

end Hence.Core.Tactic.Optima
