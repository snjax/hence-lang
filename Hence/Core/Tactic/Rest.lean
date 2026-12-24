import Hence.Core.Tactic.Compare
import Hence.Core.Tactic.Rules
import Hence.Core.Tactic.Digit

/-! The remainder of a number in limbs by a small constant. The code computes it from the remainders of the
parts: the high part times `m % d`, plus the low part, less `d` if the sum reaches `d`. -/
namespace Hence.Core.Tactic
open Lean Meta EVM
variable {m d c x y a q V Q R s t : Nat}

/-- One subtraction reduces the sum of two remainders, for every way to write its test. -/
theorem once_sum (hx : x < d) (hy : y < d) : x + y - d * flag (d ≤ x + y) = (x + y)%d := by
  unfold flag
  split
  · next h => rw [Nat.mul_one,Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  · next h => rw [Nat.mul_zero,Nat.sub_zero,Nat.mod_eq_of_lt (by omega)]
theorem once_left (hx : x < d) (hy : y < d) : x + y - d * flag (d - x ≤ y) = (x + y)%d := by
  rw [← once_sum hx hy]
  have : (d - x ≤ y) ↔ (d ≤ x + y) := by omega
  unfold flag; simp only [this]
theorem once_right (hx : x < d) (hy : y < d) : x + y - d * flag (d - y ≤ x) = (x + y)%d := by
  rw [Nat.add_comm x y]; exact once_left hy hx

theorem once_above {k : Nat} (hk : Nat.beq (k+1) d = true) (hx : x < d) (hy : y < d) :
    x + y - d * flag (k < x + y) = (x + y)%d := by
  rw [← once_sum hx hy,← Nat.eq_of_beq_eq_true hk]; rfl

theorem less_multiple (h : q = a/d) : a - d*q = a%d := by rw [h]; exact (Nat.mod_def a d).symm

/-- The parts of `V` meet in the remainder. -/
theorem rest_limbs (hc : m%d = c) (hQ : Q = V/m) (hs : s = c*Q + V%m + R) : s%d = (V + R)%d := by
  have e : (c*Q + V%m)%d = V%d := by
    rw [hQ,← hc]
    conv => rhs; rw [← Nat.div_add_mod V m]
    rw [Nat.add_mod,Nat.mod_mul_mod,← Nat.add_mod]
  rw [hs,Nat.add_mod,e,← Nat.add_mod]

/-- The same without a rest. With `R = 0` the kernel would have to see that `V + 0` is `V`, and for that it takes a
product with `2^256` in `V` apart, unit by unit. -/
theorem rest_limbs_only (hc : m%d = c) (hQ : Q = V/m) (hs : s = c*Q + V%m) : s%d = V%d := rest_limbs (R := 0) hc hQ hs

private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

/-- `a - b` as a remainder: `b` is `d` times the quotient, or `d` where a sum of two remainders reaches it. -/
def restDifference? (under : Expr → Expr → M (Option Expr)) (quotient : Expr → Expr → Expr × Option Expr) (e a b : Expr) :
    M (Option Simp.Result) := do
  let some (u,v) := bin? b ``HMul.hMul | return none
  if (lit? u).isNone && (lit? v).isNone then
    -- An unknown divisor. The code computes the quotient from the whole number, and `a` can be its upper part.
    for (d,q,swap) in [(u,v,false),(v,u,true)] do
      let some (A,k) := bin? q ``HDiv.hDiv | continue
      let h ← if k == d then
          let quotient := .lam `n (mkConst ``Nat) (mkNatDiv (.bvar 0) d) .default
          (← Mono.equal? A a).mapM fun h => do mkExpectedTypeHint (← mkCongrArg quotient h) (mkNatEq q (mkNatDiv a d))
        else quotientPart? q a d
      let some h := h | continue
      let mut pf := C ``less_multiple #[d,a,q,h]
      if swap then
        let F := .lam `n (mkConst ``Nat) (mkNatSub a (.bvar 0)) .default
        pf ← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg F (C ``Nat.mul_comm #[q,d])) (mkNatEq e (mkNatSub a (mkNatMul d q)))) pf
      let r := mkNatMod a d
      return some {expr := r, proof? := ← mkExpectedTypeHint pf (mkNatEq e r)}
    return none
  let (d,q,swap) ← if (lit? u).isSome then pure (u,v,false) else if (lit? v).isSome then pure (v,u,true) else return none
  unless (lit? d).any (0 < ·) do return none
  let finish (r pf : Expr) : M (Option Simp.Result) := do
    -- `pf : a - d*q = r`
    let mut pf := pf
    if swap then
      let F := .lam `n (mkConst ``Nat) (mkNatSub a (.bvar 0)) .default
      pf ← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg F (C ``Nat.mul_comm #[q,d])) (mkNatEq e (mkNatSub a (mkNatMul d q)))) pf
    return some {expr := r, proof? := ← mkExpectedTypeHint pf (mkNatEq e r)}
  let (Q,h) := quotient a d
  if q == Q then
    let h ← match h with
      | some h => pure h
      | none => mkEqRefl q
    return ← finish (mkNatMod a d) (C ``less_multiple #[d,a,q,← mkExpectedTypeHint h (mkNatEq q (mkNatDiv a d))])
  let .app (.app (.const ``EVM.flag _) p) _ := q | return none
  let some (x,y) := bin? a ``HAdd.hAdd | return none
  if let some (k,r) := rel? p ``LT.lt then
    unless r == a && (lit? k).map (· + 1) == lit? d do return none
    let (some hx,some hy) := (← under x d,← under y d) | return none
    return ← finish (mkNatMod a d) (C ``once_above #[d,x,y,k,yes,hx,hy])
  let some (l,r) := rel? p ``LE.le | return none
  let some rule := if l == d && r == a then some ``once_sum
    else if l == mkNatSub d x && r == y then some ``once_left
    else if l == mkNatSub d y && r == x then some ``once_right else none | return none
  let (some hx,some hy) := (← under x d,← under y d) | return none
  finish (mkNatMod a d) (C rule #[d,x,y,hx,hy])

private partial def summands (e : Expr) : Array Expr :=
  match bin? e ``HAdd.hAdd with
  | some (a,b) => summands a ++ summands b
  | none => #[e]

/-- `(c*(V/m) + V%m + R) % d` with `c = m%d` is `(V + R) % d`. The quotient may have another form. -/
def restLimbs? (highPart : Expr → Expr → Array Expr → M (Expr × Option Expr)) (e x d : Expr) : M (Option Simp.Result) := do
  let some D := lit? d | return none
  let S := summands x
  if D = 0 || S.size < 2 then return none
  for i in [0:S.size] do
    let some (V,m) := bin? S[i]! ``HMod.hMod | continue
    let some N := lit? m | continue
    let c := N % D
    unless D < N && c != 0 do continue
    let (Q,h) ← highPart V m (S.eraseIdxIfInBounds i)
    let some j := S.findIdx? fun t => t == mkNatMul (L c) Q || t == mkNatMul Q (L c) || c == 1 && t == Q | continue
    let rest := (S.zipIdx.filter fun (_,k) => k != i && k != j).map (·.1)
    let R := rest.foldl (init := none) fun (r : Option Expr) t => some (match r with | none => t | some r => mkNatAdd r t)
    let both := mkNatAdd (mkNatMul (L c) Q) S[i]!
    let some hs ← Mono.equal? x (match R with | none => both | some R => mkNatAdd both R) | continue
    let h ← match h with
      | some h => pure h
      | none => mkEqRefl Q
    let hc ← mkExpectedTypeHint (← mkEqRefl (L c)) (mkNatEq (mkNatMod m d) (L c))
    let r := mkNatMod (match R with | none => V | some R => mkNatAdd V R) d
    let hQ ← mkExpectedTypeHint h (mkNatEq Q (mkNatDiv V m))
    let pf := match R with
      | none => C ``rest_limbs_only #[m,d,L c,V,Q,x,hc,hQ,hs]
      | some R => C ``rest_limbs #[m,d,L c,V,Q,R,x,hc,hQ,hs]
    return some {expr := r, proof? := ← mkExpectedTypeHint pf (mkNatEq e r)}
  return none

end Hence.Core.Tactic
