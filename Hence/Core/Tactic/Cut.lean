import Hence.Core.Tactic.Digit

/-!
A long number that is shifted by a part of a word. Its new words come from two of the old ones: the upper part of
one and the lower part of the next. Code with a divisor of two words makes the dividend from such parts.
-/
namespace Hence.Core.Tactic
open Lean Meta

/-- `Q` and `X` are `V/m` and `V/s` as they are written in normal form. -/
theorem cut_meet {V m s c Q X : Nat} (pos : 0 < s) (h : m = s*c) (hQ : Q = V/m) (hX : X = V/s) : V%m/s + c*Q = X := by
  subst hQ hX
  conv => rhs; rw [← Nat.div_add_mod V m,h,Nat.mul_assoc,Nat.mul_add_div pos]
  rw [← h,Nat.add_comm]
/-- The same if the part of the next word is reduced to a word. -/
theorem cut_meet_word {V m s c Q X n w r : Nat} (pos : 0 < s) (more : 0 < c) (h : m = s*c) (hw : w = c*n) (hr : r = c*Q)
    (hQ : Q = V/m) (hX : X = V/s) : V%m/s + r%w = X%w := by
  have low : V%m/s < c := Nat.div_lt_of_lt_mul (h ▸ Nat.mod_lt _ (h ▸ Nat.mul_pos pos more))
  rw [← cut_meet pos h hQ hX,hw,hr,Nat.mul_mod_mul_left,Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
    Nat.add_mul_div_left _ _ more,Nat.div_eq_of_lt low,Nat.zero_add]

/-- `w*(V%m/s) + w*(m/s)*(V/m)` is `w*(V/s)` if `s` divides `m`. -/
def cut? (e : Expr) : M (Option Simp.Result) := do
  let atoms ← Mono.atomsOf e
  for H in atoms do
    let some (T,s) := bin? H ``HDiv.hDiv | continue
    let some (V,m) := bin? T ``HMod.hMod | continue
    let (some S,some N) := (lit? s,lit? m) | continue
    unless 1 < S && S < N && N%S = 0 do continue
    let c := N/S
    let less (x : Nat) : MetaM Expr := mkDecideProof (mkNatLT (mkNatLit 0) (mkNatLit x))
    let product (n a b : Nat) : MetaM Expr := mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n))
      (mkNatEq (mkNatLit n) (mkNatMul (mkNatLit a) (mkNatLit b)))
    -- `V/k` in normal form
    let quotient (k : Nat) : MetaM (Expr × Expr) := do
      if let some (W,j) := bin? V ``HDiv.hDiv then
        if let some J := lit? j then
          let q := mkNatDiv W (mkNatLit (J*k))
          let F := .lam `n (mkConst ``Nat) (mkNatDiv W (.bvar 0)) .default
          let one ← mkCongrArg F (← product (J*k) J k)
          let two ← mkEqSymm (mkApp3 (mkConst ``Nat.div_div_eq_div_mul) W (mkNatLit J) (mkNatLit k))
          return (q,← mkExpectedTypeHint (← mkEqTrans one two) (mkNatEq q (mkNatDiv V (mkNatLit k))))
      let q := mkNatDiv V (mkNatLit k)
      return (q,← mkEqRefl q)
    let ((Q,hQ),(X,hX)) := (← quotient N,← quotient S)
    let mut found := none
    if atoms.contains Q then
      let pf ← mkAppM ``cut_meet #[← less S,← product N S c,hQ,hX]
      found := some (mkNatAdd H (mkNatMul (mkNatLit c) Q),X,pf)
    else for R in atoms do
      let some (r,w) := bin? R ``HMod.hMod | continue
      let some K := lit? w | continue
      unless 0 < K && K%c = 0 do continue
      let some hr ← Mono.equal? r (mkNatMul (mkNatLit c) Q) | continue
      let pf ← mkAppM ``cut_meet_word #[← less S,← less c,← product N S c,← product K c (K/c),hr,hQ,hX]
      found := some (mkNatAdd H R,mkNatMod X w,pf)
      break
    let some (front,new,pf) := found | continue
    let pf ← mkExpectedTypeHint pf (mkNatEq front new)
    for w in ← Mono.cofactors e H do
      let times (x : Expr) := if lit? w == some 1 then x else mkNatMul w x
      let some o ← Mono.minus? e (times front) | continue
      let rest (x : Expr) := if lit? o == some 0 then x else mkNatAdd x o
      let some q ← Mono.equal? e (rest (times front)) | continue
      let F := .lam `n (mkConst ``Nat) (rest (times (.bvar 0))) .default
      let r := rest (times new)
      return some {expr := r, proof? := ← mkEqTrans q (← mkExpectedTypeHint (← mkCongrArg F pf) (mkNatEq (rest (times front)) r))}
  return none

end Hence.Core.Tactic
