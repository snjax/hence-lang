import Hence.Core.Math.Slope
import Hence.Core.Tactic.Arith

/-!
The end of a search for the last number that satisfies a test. The test is antitone because of its form, and a difference
with a common factor is multiplied out. What remains is a comparison of two conditions on the unknown.
-/
namespace Hence.Core.Tactic.Slope
open Lean Meta Math

private def lam (z e : Expr) : MetaM Expr := mkLambdaFVars #[z] e

/-- A proof that `e` never falls (`up`) or never rises as `z` grows. -/
partial def monotone? (z e : Expr) (up : Bool) : MetaM (Option Expr) := do
  let both (rise fall : Name) (a b : Expr) (other : Bool := up) : MetaM (Option Expr) := do
    let some p ← monotone? z a up | return none
    let some q ← monotone? z b other | return none
    return some (mkAppN (mkConst (if up then rise else fall)) #[← lam z a,← lam z b,p,q])
  let one (rise fall : Name) (a n : Expr) : MetaM (Option Expr) := do
    if n.containsFVar z.fvarId! then return none
    let some p ← monotone? z a up | return none
    return some (mkAppN (mkConst (if up then rise else fall)) #[← lam z a,p,n])
  if !e.containsFVar z.fvarId! then return some (mkApp (mkConst (if up then ``Rises.const else ``Falls.const)) e)
  if e == z then return if up then some (mkConst ``Rises.id) else none
  if let some (a,b) := bin? e ``HAdd.hAdd then return ← both ``Rises.add ``Falls.add a b
  if let some (a,b) := bin? e ``HMul.hMul then return ← both ``Rises.mul ``Falls.mul a b
  if let some (a,b) := bin? e ``HSub.hSub then return ← both ``Rises.sub ``Falls.sub a b !up
  if let some (a,n) := bin? e ``HDiv.hDiv then return ← one ``Rises.div ``Falls.div a n
  if let some (a,n) := bin? e ``HPow.hPow then return ← one ``Rises.pow ``Falls.pow a n
  return none

/-- A proof that the condition `p` on `z` holds up to some number at most. -/
partial def down? (z p : Expr) : MetaM (Option Expr) := do
  if !p.containsFVar z.fvarId! then return some (mkApp (mkConst ``Down.const) p)
  match p with
  | .app (.app (.const op _) a) b =>
    unless op == ``And || op == ``Or do return none
    let some h ← down? z a | return none
    let some k ← down? z b | return none
    return some (mkAppN (mkConst (if op == ``And then ``Down.and else ``Down.or)) #[← lam z a,← lam z b,h,k])
  | _ =>
    for (r,rule) in [(``LE.le,``Down.le),(``LT.lt,``Down.lt)] do
      if let some (a,b) := rel? p r then
        let some h ← monotone? z a true | return none
        let some k ← monotone? z b false | return none
        return some (mkAppN (mkConst rule) #[← lam z a,← lam z b,h,k])
    return none

/-- `f` with a proof of `y = f*d`, if the product `y` has the factor `d`. -/
partial def factor? (y d : Expr) : Option (Expr × Expr) :=
  if y == d then some (mkNatLit 1,mkApp (mkConst ``factor_self) d) else do
    let (u,v) ← bin? y ``HMul.hMul
    match factor? u d with
    | some (f,e) => some (mkNatMul f v,mkAppN (mkConst ``factor_left) #[u,v,f,d,e])
    | none =>
      let (f,e) ← factor? v d
      some (mkNatMul u f,mkAppN (mkConst ``factor_right) #[u,v,f,d,e])

/-- A difference with the unknown among the factors of `y`: `a-b`, the other factor, and the proof of `y = f*(a-b)`. -/
partial def difference? (z y : Expr) : Option (Expr × Expr × Expr × Expr) := do
  let rec find (e : Expr) : Option (Expr × Expr) :=
    match bin? e ``HSub.hSub with
    | some (a,b) => if e.containsFVar z.fvarId! then some (a,b) else none
    | none => do
      let (u,v) ← bin? e ``HMul.hMul
      find u <|> find v
  let (a,b) ← find y
  let (f,e) ← factor? y (mkNatSub a b)
  return (a,b,f,e)

theorem factor_zero {x y : Nat} (h : x*y = 0) : x = 0 ∨ y = 0 := Nat.mul_eq_zero.mp h
theorem factor_zero_left {x : Nat} (h : x = 0) (y : Nat) : x*y = 0 := by rw [h,Nat.zero_mul]
theorem factor_zero_right (x : Nat) {y : Nat} (h : y = 0) : x*y = 0 := by rw [h,Nat.mul_zero]

/-- A proof of `z = 0` from `h : x = 0`, where a sum has a part that is only a power of `z`. -/
partial def rootZero? (z x h : Expr) : MetaM (Option Expr) := do
  if x == z then return some h
  if let some (a,b) := bin? x ``HAdd.hAdd then
    if let some r ← rootZero? z a (← mkAppM ``Nat.eq_zero_of_add_eq_zero_right #[h]) then return some r
    return ← rootZero? z b (← mkAppM ``Nat.eq_zero_of_add_eq_zero_left #[h])
  if let some (a,b) := bin? x ``HMul.hMul then
    let arm (e : Expr) : MetaM (Option Expr) := do
      withLocalDeclD `h (mkNatEq e (mkNatLit 0)) fun h => do
        (← rootZero? z e h).mapM fun r => mkLambdaFVars #[h] r
    let (some l,some r) := (← arm a,← arm b) | return none
    return some (← mkAppM ``Or.elim #[← mkAppM ``factor_zero #[h],l,r])
  return none

/-- A proof of `a = 0` from `h : z = 0`. -/
partial def zeroAt? (z a h : Expr) : MetaM (Option Expr) := do
  if a == z then return some h
  let some (x,y) := bin? a ``HMul.hMul | return none
  if let some p ← zeroAt? z x h then return some (← mkAppM ``factor_zero_left #[p,y])
  let some p ← zeroAt? z y h | return none
  return some (← mkAppM ``factor_zero_right #[x,p])

/-- A proof of `u = 0 → a = 0`: `u` is zero only at `z = 0`, and there `a` is zero too. -/
def vanishes? (z u a : Expr) : MetaM (Option Expr) :=
  withLocalDeclD `h (mkNatEq u (mkNatLit 0)) fun h => do
    let some r ← rootZero? z u h | return none
    let some p ← zeroAt? z a r | return none
    return some (← mkLambdaFVars #[h] p)

/-- A strict comparison against the product already excludes a zero difference.
The guard on the subtraction can stay non-strict when the search shares its test with a maximum. -/
theorem strict_product {x y f a b : Nat} (e : y = f*(b-a)) :
    a ≤ b ∧ x < y ↔ x + f*a < f*b := by
  rw [← lt_apart e]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨Nat.lt_of_not_ge fun le => ?_,h⟩
    rw [e,Nat.sub_eq_zero_of_le le,Nat.mul_zero] at h
    exact Nat.not_lt_zero _ h
  · exact fun ⟨l,h⟩ => ⟨Nat.le_of_lt l,h⟩

/-- An equivalent of the test `p` without the subtraction, the proof, and what this proof still needs. `at?` is a number
that passes the test, with the proof. -/
def apart? (g : MVarId) (z p : Expr) (at? : Option (Expr × Expr)) : MetaM (Option (Expr × Expr × Option MVarId)) := do
  if let .app (.app (.const ``And _) l) r := p then
    if let some (u,y) := rel? r ``LT.lt then
      for (guard,rule) in [(``LT.lt,``lt_apart),(``LE.le,``strict_product)] do
        if let some (a,b) := rel? l guard then
          if let some (f,e) := factor? y (mkNatSub b a) then
            return some (mkNatLT (mkNatAdd u (mkNatMul f a)) (mkNatMul f b),mkAppN (mkConst rule) #[u,y,f,a,b,e],none)
    if let (some (a,b),some (u,y)) := (rel? l ``LE.le,rel? r ``LE.le) then
      if let some (f,e) := factor? y (mkNatSub b a) then
        if f.containsFVar z.fvarId! then return none
        if let some gone ← vanishes? z u a then
          return some (mkNatLE (mkNatAdd u (mkNatMul f a)) (mkNatMul f b),mkAppN (mkConst ``le_apart_zero) #[u,y,f,a,b,e,gone],none)
        let pos ← g.withContext <| mkFreshExprSyntheticOpaqueMVar (mkNatLT (mkNatLit 0) f)
        return some (mkNatLE (mkNatAdd u (mkNatMul f a)) (mkNatMul f b),mkAppN (mkConst ``le_apart) #[u,y,f,a,b,e,pos],pos.mvarId!)
    return none
  -- the test holds somewhere, so its limit is large enough
  let limit (fact : Expr) (proof : Expr → Expr → Expr) : MetaM (Expr × Option MVarId) := do
    if let some (x,here) := at? then return (proof x here,none)
    let m ← g.withContext <| mkFreshExprSyntheticOpaqueMVar fact
    return (m,m.mvarId!)
  if let some (y,r) := rel? p ``LT.lt then
    if let some (a,b,f,e) := difference? z y then
      if r.containsFVar z.fvarId! then return none
      let (pos,need) ← limit (mkNatLT (mkNatLit 0) r) fun x here =>
        let y := y.replaceFVar z x
        mkAppN (mkConst ``Nat.lt_of_le_of_lt) #[mkNatLit 0,y,r,mkApp (mkConst ``Nat.zero_le) y,here]
      return some (mkNatLT (mkNatMul f a) (mkNatAdd (mkNatMul f b) r),mkAppN (mkConst ``surplus_lt) #[y,f,a,b,r,e,pos],need)
  if let some (s,r) := rel? p ``LE.le then
    if let some (y,c) := bin? s ``HAdd.hAdd then
      if let some (a,b,f,e) := difference? z y then
        if r.containsFVar z.fvarId! || c.containsFVar z.fvarId! then return none
        let (fits,need) ← limit (mkNatLE c r) fun x here =>
          let y := y.replaceFVar z x
          mkAppN (mkConst ``Nat.le_trans) #[c,mkNatAdd y c,r,mkApp2 (mkConst ``Nat.le_add_left) c y,here]
        return some (mkNatLE (mkNatAdd (mkNatMul f a) c) (mkNatAdd (mkNatMul f b) r),
          mkAppN (mkConst ``surplus_le) #[y,f,a,b,c,r,e,fits],need)
  return none

/-- Opens `IsMax Q x` or `IsMin Q x` with the search `h : Halving.Inv P H lo hi`, which has ended by `done`. What remains is
where the solution stands, and that both conditions agree. -/
def exit? (g : MVarId) (max : Bool) (p h done : Expr) : MetaM (Option (List MVarId)) := g.withContext do
  let P := p.getArg! 0
  let lo := p.getArg! 2
  withLocalDeclD `z Nat.mkType fun z => do
    let body := (P.beta #[z]).headBeta
    let some down ← down? z body | return none
    let here ← mkAppM ``And.left #[← mkAppM ``And.right #[← mkAppM ``And.right #[h]]]
    let (R,form,need) := (← apart? g z body (some (lo,here))).getD (body,mkApp (mkConst ``Iff.refl) body,none)
    let as := (← instantiateMVars (← g.getType)).getAppArgs
    let goals ← g.apply (mkAppN (mkConst (if max then ``Halving.greatest else ``Halving.least))
      #[P,as[0]!,lo,p.getArg! 3,p.getArg! 1,← lam z R,as[1]!,h,done,down,← lam z form])
    return some (need.toList ++ goals)

/-- Opens `Halving.Inv P H x (x+1)` with `h : Top Q x`. What remains is that `x` passes, that it is below the limit, and that
both conditions agree. -/
def top? (g : MVarId) (Q h : Expr) : MetaM (Option (List MVarId)) := g.withContext do
  let as := (← instantiateMVars (← g.getType)).getAppArgs
  let (P,H,x) := (as[0]!,as[1]!,as[2]!)
  withLocalDeclD `z Nat.mkType fun z => do
    let body := (P.beta #[z]).headBeta
    let (R,form,need) := (← apart? g z body none).getD (body,mkApp (mkConst ``Iff.refl) body,none)
    let goals ← g.apply (mkAppN (mkConst ``Halving.of_top) #[P,H,Q,← lam z R,x,h,← lam z form])
    return some (need.toList ++ goals)

end Hence.Core.Tactic.Slope
