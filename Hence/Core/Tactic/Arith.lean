import Lean
import Hence.Core.Tactic.Word

/-!
Bounds, removal of wraps and closing steps for conditions over words.

Facts are normalized in order and recorded in a table of inequalities. A bound for a term is
computed from its structure and from the table, always with a proof. A word operation loses its
modulus when the bound allows it. What remains is ordinary arithmetic over `Nat`.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- Inequalities by term: `above e` lists `(t, proof of e ≤ t)`, `below e` lists `(t, proof of t ≤ e)`. -/
structure State where
  above : ExprMap (Array (Expr × Expr)) := {}
  below : ExprMap (Array (Expr × Expr)) := {}
  /-- Proofs of all normalized facts, for the linear solver. -/
  facts : Array Expr := #[]
  hi : ExprMap (Option (Nat × Expr)) := {}
  lo : ExprMap (Nat × Expr) := {}
  /-- Known optima: greatest or least, condition, value, proof. -/
  optima : Array (Bool × Expr × Expr × Expr) := #[]
  /-- Atoms of all polynomials seen so far. Their order fixes the order of monomials. -/
  atoms : Array Expr := #[]
  /-- Loop invariants as they were stated, with proofs. -/
  raw : Array (Expr × Expr) := #[]
  /-- Definitions `v = t` of opaque terms, with proofs. -/
  defs : ExprMap (Expr × Expr) := {}
  /-- Propositions known to hold or to fail. -/
  truths : ExprMap (Bool × Expr) := {}
  cyclic : Bool := false
  /-- Results of the linear solver on side conditions. -/
  asked : ExprMap (Option Expr) := {}

abbrev M := StateRefT State MetaM

def lit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .const ``EVM.modulus _ => some EVM.modulus
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

/-- Binary operation on `Nat`, by the name of its overloaded function. -/
def bin? (e : Expr) (f : Name) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.app (.app (.app (.app (.const g _) t) _) _) _) a) b =>
    if g == f && t.isConstOf ``Nat then some (a,b) else none
  | _ => none

def rel? (e : Expr) (f : Name) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.app (.app (.const g _) t) _) a) b =>
    if g == f && t.isConstOf ``Nat then some (a,b) else none
  | _ => none

def eq? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.app (.const ``Eq _) t) a) b => if t.isConstOf ``Nat then some (a,b) else none
  | _ => none

mutual
/-- Least known literal `n` with a proof of `e ≤ n`. -/
partial def hi (e : Expr) : M (Option (Nat × Expr)) := do
  if let some n := lit? e then return some (n,C ``hi_lit #[e,L n,yes])
  if let some r := (← get).hi[e]? then
    if r.isNone then modify ({· with cyclic := true})
    return r
  modify fun s => {s with hi := s.hi.insert e none}
  let outer := (← get).cyclic
  modify ({· with cyclic := false})
  let mut best ← hiShape e
  for (t,pf) in (← get).above.getD e #[] do
    if let some (n,p) ← hi t then
      if best.all (n < ·.1) then best := some (n,C ``hi_trans #[e,t,L n,pf,p])
  let cyclic := (← get).cyclic
  modify fun s => {s with
    hi := if cyclic || best.isNone then s.hi.erase e else s.hi.insert e best
    cyclic := cyclic || outer}
  return best

partial def hiShape (e : Expr) : M (Option (Nat × Expr)) := do
  let two (a b : Expr) := do return (← hi a,← hi b)
  if let some (a,b) := bin? e ``HAdd.hAdd then
    let (some (A,p),some (B,q)) ← two a b | return none
    return some (A+B,C ``hi_add #[a,b,L A,L B,L (A+B),p,q,yes])
  if let some (a,b) := bin? e ``HMul.hMul then
    let (some (A,p),some (B,q)) ← two a b | return none
    if (A*B).log2 > 4096 then return none
    return some (A*B,C ``hi_mul #[a,b,L A,L B,L (A*B),p,q,yes])
  if let some (a,b) := bin? e ``HSub.hSub then
    let some (A,p) ← hi a | return none
    let (B,q) ← lo b
    if B = 0 then return some (A,C ``hi_sub #[a,b,L A,p])
    return some (A-B,C ``hi_sub' #[a,b,L A,L B,L (A-B),p,q,yes])
  if let some (a,b) := bin? e ``HDiv.hDiv then
    let mut best := none
    if let some (A,p) ← hi a then
      let (B,q) ← lo b
      best := some (if B = 0 then (A,C ``hi_div' #[a,b,L A,p])
        else (A/B,C ``hi_div #[a,b,L A,L B,L (A/B),p,q,yes,yes]))
    -- A share of an amount is at most the amount.
    if let some (x,y) := bin? a ``HMul.hMul then
      for (n,x,y) in [(``mul_div_le_right,x,y),(``mul_div_le_left,y,x)] do
        if let some (Y,p) ← hi y then
          if best.all (Y < ·.1) then
            if let some le ← quickLe x b then
              let (u,v) := if n == ``mul_div_le_right then (x,y) else (y,x)
              best := some (Y,C ``hi_trans #[e,y,L Y,C n #[u,v,b,le],p])
    return best
  if let some (a,b) := bin? e ``HMod.hMod then
    let mut best := none
    if let some (B,q) ← hi b then
      let (l,p) ← lo b
      if 0 < l then best := some (B-1,C ``hi_mod' #[a,b,L B,q,C ``pos_of_lo #[b,L l,p,yes]])
    if let some (A,p) ← hi a then
      if best.all (A < ·.1) then best := some (A,C ``hi_mod #[a,b,L A,p])
    return best
  if let some (a,n) := bin? e ``HPow.hPow then
    let some k := lit? n | do
      let (some (A,p),some (N,q)) ← two a n | return none
      if A = 0 || (A.log2+1)*N > 4096 then return none
      return some (A^N,C ``hi_power #[a,L A,n,L N,L (A^N),p,q,yes,yes])
    let some (A,p) ← hi a | return none
    if A.log2 * k > 4096 then return none
    return some (A^k,C ``hi_pow #[a,L A,L (A^k),n,p,yes])
  if let some (a,b) := bin? e ``HAnd.hAnd then
    match ← two a b with
    | (some (A,p),some (B,q)) =>
      return some (if A ≤ B then (A,C ``hi_and_left #[a,b,L A,p]) else (B,C ``hi_and_right #[a,b,L B,q]))
    | (some (A,p),none) => return some (A,C ``hi_and_left #[a,b,L A,p])
    | (none,some (B,q)) => return some (B,C ``hi_and_right #[a,b,L B,q])
    | _ => return none
  for (op,rule) in [(``HOr.hOr,``hi_or),(``HXor.hXor,``hi_xor)] do
    if let some (a,b) := bin? e op then
      let (some (A,p),some (B,q)) ← two a b | return none
      let n := (max A B).log2+1
      return some (2^n-1,← mkExpectedTypeHint (C rule #[a,b,L A,L B,L n,p,q,yes,yes])
        (← mkAppM ``LE.le #[e,L (2^n-1)]))
  match e with
  | .app (.app (.const ``EVM.flag _) p) d => return some (1,mkApp2 (mkConst ``hi_flag) p d)
  | .app (.app (.app (.app (.app (.const ``ite _) t) c) d) a) b =>
    unless t.isConstOf ``Nat do return none
    let (some (A,p),some (B,q)) ← two a b | return none
    let m := max A B
    return some (m,C ``hi_ite #[a,b,L m,c,d,C ``hi_weaken #[a,L A,L m,p,yes],C ``hi_weaken #[b,L B,L m,q,yes]])
  | .app (.app (.app (.app (.const ``Min.min _) t) _) a) b =>
    unless t.isConstOf ``Nat do return none
    match ← two a b with
    | (some (A,p),some (B,q)) =>
      return some (if A ≤ B then (A,C ``hi_min_left #[a,b,L A,p]) else (B,C ``hi_min_right #[a,b,L B,q]))
    | (some (A,p),none) => return some (A,C ``hi_min_left #[a,b,L A,p])
    | (none,some (B,q)) => return some (B,C ``hi_min_right #[a,b,L B,q])
    | _ => return none
  | .app (.app (.app (.app (.const ``Max.max _) t) _) a) b =>
    unless t.isConstOf ``Nat do return none
    let (some (A,p),some (B,q)) ← two a b | return none
    let m := max A B
    return some (m,C ``hi_max #[a,b,L m,C ``hi_weaken #[a,L A,L m,p,yes],C ``hi_weaken #[b,L B,L m,q,yes]])
  | _ => return none

/-- Greatest known literal `n` with a proof of `n ≤ e`. -/
partial def lo (e : Expr) : M (Nat × Expr) := do
  if let some n := lit? e then return (n,C ``lo_lit #[e,L n,yes])
  if let some r := (← get).lo[e]? then return r
  let zero := (0,C ``lo_zero #[e])
  modify fun s => {s with lo := s.lo.insert e zero}
  let mut best ← loShape e zero
  for (t,pf) in (← get).below.getD e #[] do
    let (n,p) ← lo t
    if best.1 < n then best := (n,C ``Nat.le_trans #[L n,t,e,p,pf])
  -- A zero may only mean that the term is being computed.
  modify fun s => {s with lo := if best.1 = 0 then s.lo.erase e else s.lo.insert e best}
  return best

partial def loShape (e : Expr) (zero : Nat × Expr) : M (Nat × Expr) := do
  if let some (a,b) := bin? e ``HAdd.hAdd then
    let (A,p) ← lo a; let (B,q) ← lo b
    return (A+B,C ``lo_add #[a,b,L A,L B,L (A+B),p,q,yes])
  if let some (a,b) := bin? e ``HMul.hMul then
    let (A,p) ← lo a; let (B,q) ← lo b
    if (A*B).log2 > 4096 then return zero
    return (A*B,C ``lo_mul #[a,b,L A,L B,L (A*B),p,q,yes])
  if let some (a,b) := bin? e ``HSub.hSub then
    let (A,p) ← lo a
    if let some (B,q) ← hi b then
      if B < A then return (A-B,C ``lo_sub #[a,b,L A,L B,L (A-B),p,q,yes])
    for (t,h) in (← get).below.getD a #[] do
      if let some (x,k) := bin? t ``HAdd.hAdd then
        if x == b then
          let (K,q) ← lo k
          if 0 < K then return (K,C ``lo_gap #[a,b,k,L K,h,q])
    return zero
  if let some (a,b) := bin? e ``HDiv.hDiv then
    let (A,p) ← lo a; let (l,pos) ← lo b
    if A = 0 || l = 0 then return zero
    let some (B,q) ← hi b | return zero
    return (A/B,C ``lo_div #[a,b,L A,L B,L (A/B),p,q,C ``pos_of_lo #[b,L l,pos,yes],yes])
  if let some (a,n) := bin? e ``HPow.hPow then
    let (A,p) ← lo a
    let some k := lit? n | do
      if A = 0 then return zero
      return (1,C ``lo_power #[a,n,C ``lo_weaken #[a,L A,L 1,p,yes]])
    if A.log2 * k > 4096 then return zero
    return (A^k,C ``lo_pow #[a,L A,L (A^k),n,p,yes])
  match e with
  | .app (.app (.app (.app (.app (.const ``ite _) t) c) d) a) b =>
    unless t.isConstOf ``Nat do return zero
    let (A,p) ← lo a; let (B,q) ← lo b
    let m := min A B
    return (m,C ``lo_ite #[a,b,L m,c,d,C ``lo_weaken #[a,L A,L m,p,yes],C ``lo_weaken #[b,L B,L m,q,yes]])
  | .app (.app (.app (.app (.const ``Max.max _) t) _) a) b =>
    unless t.isConstOf ``Nat do return zero
    let (A,p) ← lo a; let (B,q) ← lo b
    return if A ≥ B then (A,C ``lo_max_left #[a,b,L A,p]) else (B,C ``lo_max_right #[a,b,L B,q])
  | _ => return zero

/-- `a ≤ b` from bounds, the table and monotonicity, without the linear solver. -/
partial def quickLe (a b : Expr) (depth : Nat := 4) : M (Option Expr) := do
  if a == b then return some (C ``Nat.le_refl #[a])
  if let some (A,p) ← hi a then
    let (B,q) ← lo b
    if A ≤ B then return some (C ``le_of_ends #[a,b,L A,L B,p,q,yes])
  for (t,pf) in (← get).above.getD a #[] do
    if t == b then return some pf
  if depth = 0 then return none
  for (t,pf) in (← get).above.getD a #[] do
    if (lit? t).isNone then
      if let some q ← quickLe t b (depth-1) then return some (C ``Nat.le_trans #[a,t,b,pf,q])
  if let some (x,y) := bin? a ``HDiv.hDiv then
    if let some (u,v) := bin? x ``HMul.hMul then
      if let some p ← quickLe v b (depth-1) then
        if let some q ← quickLe u y (depth-1) then
          return some (C ``Nat.le_trans #[a,v,b,C ``mul_div_le_right #[u,v,y,q],p])
      if let some p ← quickLe u b (depth-1) then
        if let some q ← quickLe v y (depth-1) then
          return some (C ``Nat.le_trans #[a,u,b,C ``mul_div_le_left #[u,v,y,q],p])
    if let some p ← quickLe x b (depth-1) then
      return some (C ``Nat.le_trans #[a,x,b,C ``Nat.div_le_self #[x,y],p])
  if let some (x,y) := bin? a ``HSub.hSub then
    if let some p ← quickLe x b (depth-1) then
      return some (C ``Nat.le_trans #[a,x,b,C ``Nat.sub_le #[x,y],p])
  if let some (x,y) := bin? a ``HMul.hMul then
    if let some (u,v) := bin? b ``HMul.hMul then
      if let some p ← quickLe x u (depth-1) then
        if let some q ← quickLe y v (depth-1) then
          return some (C ``mul_both #[x,u,y,v,p,q])
  if let some (x,y) := bin? b ``HAdd.hAdd then
    if let some p ← quickLe a x (depth-1) then
      return some (C ``Nat.le_trans #[a,x,b,p,C ``Nat.le_add_right #[x,y]])
    if let some p ← quickLe a y (depth-1) then
      return some (C ``Nat.le_trans #[a,y,b,p,C ``Nat.le_add_left #[y,x]])
  return none
end

/-- Products and quotients inside a term. -/
partial def nonlinear (e : Expr) (acc : ExprSet := {}) : ExprSet := Id.run do
  if e.hasLooseBVars then return acc
  let mut acc := acc
  if (bin? e ``HDiv.hDiv).isSome || (bin? e ``HMul.hMul).isSome then
    if acc.contains e then return acc
    acc := acc.insert e
  match e with
  | .app f a => return nonlinear a (nonlinear f acc)
  | .mdata _ a => return nonlinear a acc
  | _ => return acc

/-- Facts about the products and quotients that occur, for the linear solver. -/
def saturate (goal : Expr) : M (Array Expr) := do
  let mut terms : ExprSet := nonlinear goal
  for f in (← get).facts do terms := nonlinear (← inferType f) terms
  let mut out := #[]
  let mut products := #[]
  for e in terms.toArray do
    if let some (a,b) := bin? e ``HDiv.hDiv then
      if (lit? b).isNone then
        out := out.push (C ``div_floor #[a,b])
        let (l,p) ← lo b
        if 0 < l then out := out.push (C ``div_above #[a,b,C ``pos_of_lo #[b,L l,p,yes]])
      if let some (x,y) := bin? a ``HMul.hMul then
        if let some q ← quickLe x b then out := out.push (C ``mul_div_le_right #[x,y,b,q])
        if let some q ← quickLe y b then out := out.push (C ``mul_div_le_left #[x,y,b,q])
    if let some (a,b) := bin? e ``HMul.hMul then
      if (lit? a).isNone && (lit? b).isNone then products := products.push (e,a,b)
  if products.size ≤ 24 then
    for (e,a,b) in products do
      for (f,c,d) in products do
        unless e == f do
          if let some p ← quickLe a c 2 then
            if let some q ← quickLe b d 2 then out := out.push (C ``mul_both #[a,c,b,d,p,q])
      let (A,p) ← lo a; let (B,q) ← lo b
      if 0 < A && 0 < B then
        out := out.push (C ``mul_pos' #[a,b,C ``pos_of_lo #[a,L A,p,yes],C ``pos_of_lo #[b,L B,q,yes]])
  return out

/-- Runs `k` with its own limit of heartbeats, in thousands. Exceeding it is an ordinary failure. -/
def limited {α : Type} (limit : Nat) (k : MetaM α) : MetaM (Option α) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c =>
      {c with maxHeartbeats := if c.maxHeartbeats = 0 then limit*1000 else min c.maxHeartbeats (limit*1000)})
      (some <$> k))
    (fun e => do if e.isInterrupt then throw e else saved.restore; return none)

/-- Runs the linear solver on `goal` with the given proofs. The local context is not used: it still
has the facts in their original form, and those cost the solver far more than they tell it. -/
def omega? (facts : List Expr) (goal : Expr) : MetaM (Option Expr) := do
  let r ← limited 20000 do
    let g ← mkFreshExprMVar goal
    let before ← getLCtx
    match ← g.mvarId!.falseOrByContra with
    | none => pure ()
    | some g => g.withContext do
      let mut own := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail || before.contains d.fvarId do
          if ← isProp d.type then own := own.push d.toExpr
      Elab.Tactic.Omega.omega (facts ++ own.toList) g
    instantiateMVars g
  return r

/-- Linear arithmetic from the facts. -/
def linear (goal : Expr) (extra : Array Expr := #[]) : M (Option Expr) := do
  omega? ((← get).facts ++ extra).toList goal

/-- `a ≤ b`, by the cheap rules first. -/
def proveLe (a b : Expr) : M (Option Expr) := do
  if let some p ← quickLe a b then return some p
  let goal := mkNatLE a b
  if let some r := (← get).asked[goal]? then return r
  let r ← match ← linear goal with
    | some p => pure (some p)
    | none => linear goal (← saturate goal)
  modify fun s => {s with asked := s.asked.insert goal r}
  return r

end Hence.Core.Tactic
