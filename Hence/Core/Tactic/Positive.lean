import Hence.Core.Tactic.Canonical

/-! A product above a number has no factor that is zero. The code tests a number of several words for zero, and
the normal form of that is a choice: the high part is not zero, or the factors are not. The first half says no
more than the second. As a choice it would be learned late, and nothing would know that the number is positive. -/
namespace Hence.Core.Tactic
open Lean Meta EVM

theorem factor_positive {k P v w : Nat} (h : P = v*w) (l : k < P) : ¬v = 0 := by
  rintro rfl; rw [h,Nat.zero_mul] at l; exact Nat.not_lt_zero _ l
theorem absorbed_left {p q : Prop} (h : p → q) : (p ∨ q) = q := propext ⟨fun x => x.elim h id,.inr⟩
theorem absorbed_right {p q : Prop} (h : p → q) : (q ∨ p) = q := propext ⟨fun x => x.elim id h,.inl⟩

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

/-- The proof of `q` from `l : k < P`, if `q` says only that factors of `P` are not zero. -/
private partial def factors? (k P l q : Expr) : MetaM (Option Expr) := do
  if let .app (.app (.const ``And _) a) b := q then
    let (some x,some y) := (← factors? k P l a,← factors? k P l b) | return none
    return some (C ``And.intro #[a,b,x,y])
  let some (v,z) := q.not?.bind eq? | return none
  unless lit? z == some 0 do return none
  let some w ← cofactor? P v | return none
  let some h ← Mono.equal? P (mkNatMul v w) | return none
  return some (C ``factor_positive #[k,P,v,w,h,l])

/-- `k < v*w ∨ ¬v = 0` is `¬v = 0`, in either order and for several factors. -/
def positiveParts? (e : Expr) : MetaM (Option Simp.Result) := do
  let .app (.app (.const ``Or _) p) q := e | return none
  for (l,r,rule) in [(p,q,``absorbed_left),(q,p,``absorbed_right)] do
    let some (k,P) := rel? l ``LT.lt | continue
    let implied ← withLocalDeclD `l l fun x => do
      let some h ← factors? k P x r | return none
      return some (← mkLambdaFVars #[x] h)
    if let some h := implied then
      return some {expr := r, proof? := ← mkExpectedTypeHint (C rule #[l,r,h]) (← mkEq e r)}
  return none

end Hence.Core.Tactic
