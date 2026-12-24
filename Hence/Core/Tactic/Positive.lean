import Hence.Core.Tactic.Canonical

/-! A product above a number has no factor that is zero. The code tests a number of several words for zero, and
the normal form of that is a choice: the high part is not zero, or the factors are not. The first half says no
more than the second. As a choice it would be learned late, and nothing would know that the number is positive. -/
namespace Hence.Core.Tactic
open Lean Meta EVM

theorem factor_positive {k P v w : Nat} (h : P = v*w) (l : k < P) : ¬v = 0 := by
  rintro rfl; rw [h,Nat.zero_mul] at l; exact Nat.not_lt_zero _ l
/-- A factor that is a quotient: it is not zero if its dividend reaches the divisor. -/
theorem quotient_positive {k P w x d : Nat} (h : P = x/d*w) (l : k < P) : d ≤ x :=
  (Nat.lt_or_ge x d).elim (fun lt => absurd (Nat.div_eq_of_lt lt) (factor_positive h l)) id
theorem absorbed_left {p q : Prop} (h : p → q) : (p ∨ q) = q := propext ⟨fun x => x.elim h id,.inr⟩
theorem absorbed_right {p q : Prop} (h : p → q) : (q ∨ p) = q := propext ⟨fun x => x.elim id h,.inl⟩
/-- What the second case says about the first one does not count. -/
theorem alone_left {k P : Nat} {q r : Prop} (h : r = (q ∧ P ≤ k)) : (k < P ∨ r) = (k < P ∨ q) := by
  subst h
  exact propext ⟨fun x => x.imp id And.left,fun x => (Nat.lt_or_ge k P).elim .inl fun le => x.imp id (⟨·,le⟩)⟩

private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

private partial def written (e : Expr) (acc : Array Expr) : Array Expr := match bin? e ``HMul.hMul with
  | some (a,b) => written b (written a acc)
  | none => acc.push e

/-- `w` with `P = v*w`, if `v` is a factor of the monomial `P` or of `P` as it is written, such as a sum. -/
private def cofactor? (P v : Expr) : MetaM (Option Expr) := do
  if v == P then return some (mkNatLit 1)
  let (p,as) ← (Mono.reify P).run #[]
  if let [(c,is)] := p.norm then
    if let some i := as.findIdx? (· == v) then
      if is.contains i then return some (Mono.build as [(c,is.erase i)])
  let fs := written P #[]
  let some i := fs.findIdx? (· == v) | return none
  let rest := fs.eraseIdxIfInBounds i
  let some first := rest[0]? | return none
  return some (rest.foldl mkNatMul first (start := 1))

/-- The proof of `q` from `l : k < P`, if `q` says only that factors of `P` are not zero. For a factor `x/d` the
normal form of that is `d ≤ x`. -/
private partial def factors? (k P l q : Expr) : MetaM (Option Expr) := do
  if let .app (.app (.const ``And _) a) b := q then
    let (some x,some y) := (← factors? k P l a,← factors? k P l b) | return none
    return some (C ``And.intro #[a,b,x,y])
  if let some (d,x) := rel? q ``LE.le then
    let v := mkNatDiv x d
    let some w ← cofactor? P v | return none
    let some h ← Mono.equal? P (mkNatMul v w) | return none
    return some (C ``quotient_positive #[k,P,w,x,d,h,l])
  let some (v,z) := q.not?.bind eq? | return none
  unless lit? z == some 0 do return none
  let some w ← cofactor? P v | return none
  let some h ← Mono.equal? P (mkNatMul v w) | return none
  return some (C ``factor_positive #[k,P,v,w,h,l])

/-- `q` for `q ∧ P ≤ k`, in either order. -/
private def besides? (k P r : Expr) : MetaM (Option (Expr × Expr)) := do
  let .app (.app (.const ``And _) a) b := r | return none
  if rel? b ``LE.le == some (P,k) then return some (a,← mkEqRefl r)
  if rel? a ``LE.le == some (P,k) then return some (b,← mkAppM ``propext #[mkApp2 (mkConst ``And.comm) a b])
  return none

/-- `k < v*w ∨ ¬v = 0` is `¬v = 0`, in either order and for several factors. The second case may add that the first
one does not hold. A number of three words gives that. -/
def positiveParts? (e : Expr) : MetaM (Option Simp.Result) := do
  let .app (.app (.const ``Or _) p) q := e | return none
  for (l,r,rule) in [(p,q,``absorbed_left),(q,p,``absorbed_right)] do
    let some (k,P) := rel? l ``LT.lt | continue
    let implied ← withLocalDeclD `l l fun x => do
      let some h ← factors? k P x r | return none
      return some (← mkLambdaFVars #[x] h)
    if let some h := implied then
      return some {expr := r, proof? := ← mkExpectedTypeHint (C rule #[l,r,h]) (← mkEq e r)}
    let some (r',same) ← besides? k P r | continue
    let implied ← withLocalDeclD `l l fun x => do
      let some h ← factors? k P x r' | return none
      return some (← mkLambdaFVars #[x] h)
    if let some h := implied then
      let both ← mkEqTrans (C ``alone_left #[k,P,r',r,same]) (C ``absorbed_left #[l,r',h])
      let both ← if l == p then pure both else mkEqTrans (← mkAppM ``propext #[mkApp2 (mkConst ``Or.comm) r l]) both
      return some {expr := r', proof? := ← mkExpectedTypeHint both (← mkEq e r')}
  return none

end Hence.Core.Tactic
