import Hence.Core.Math.Inverse
import Hence.Core.Tactic.Normal

/-!
Exact division by a constant. The code multiplies by the inverse of the odd part of the divisor. The
rule finds the divisor from this constant alone, and proves that it divides the number before it.
It asks for nothing else: how the code got this number, and how many words it has, do not matter.
-/
namespace Hence.Core.Tactic
open Lean Meta Math

private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def same (n : Nat) (e : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl (L n)) (mkNatEq e (L n))

/-- The inverse of an odd number modulo `2^256`. Each step doubles the number of correct bits. -/
def inverse (i : Nat) : Nat :=
  (List.range 8).foldl (fun x _ => x*(2*EVM.modulus+2 - i*x%EVM.modulus) % EVM.modulus) 1

/-- A factor that is a literal, and the other one. The flag tells that the literal stands on the left. -/
private def scaled? (e : Expr) : Option (Nat × Expr × Bool) := do
  let (a,b) ← bin? e ``HMul.hMul
  if let some n := lit? a then return (n,b,true)
  return (← lit? b,a,false)

/-- `0 < a*b` for each product in `e` of numbers that are not zero. For the linear search a product is a number that it
knows nothing about, and the remainder of `a*b-1` tells the one of `a*b` only if this is not zero. -/
private def positiveProducts (e : Expr) : M (Array Expr) := do
  let mut out := #[]
  for t in (linearAtoms e).toArray do
    let some (a,b) := bin? t ``HMul.hMul | continue
    if (lit? a).isSome || (lit? b).isSome then continue
    let (A,p) ← lo t
    if 0 < A then out := out.push (C ``pos_of_lo #[t,L A,p,yes])
  return out

/-- What `d` divides: the number, a shorter name for its quotient by `d`, and the proofs of both.
A difference is recognized as a number without its remainder, however the code computed that. -/
private def whole (v d : Expr) : M (Option (Expr × Expr × Expr × Option Expr)) := do
  if let some (n,r) := bin? v ``HSub.hSub then
    if let some h ← linear (mkNatEq r (mkNatMod n d)) (← positiveProducts n) then
      let both := C ``Inverse.rounded #[d,n,r,h]
      return some (← mkAppM ``And.left #[both],mkNatDiv n d,← mkAppM ``And.right #[both],some h)
  let some h ← linear (mkNatEq (mkNatMod v d) (L 0)) | return none
  return some (h,mkNatDiv v d,← mkEqRefl (mkNatDiv v d),none)

/-- `a % p = v/m % p`: the code took the right high word, as far as its bits are used. It may be the high word of the
number, or what `d` leaves of it. -/
private partial def upper (a v d m p : Expr) (rest : Option Expr) : M (Option Expr) := do
  let goal (h : Expr) := mkNatEq (mkNatMod a p) (mkNatMod h p)
  let extra (x : Expr) : M (Array Expr) := return (← under x m).toArray
  let mod (e : Expr) : MetaM Expr := mkCongrArg (.lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) p) .default) e
  if let (some (n,r),some h) := (bin? v ``HSub.hSub,rest) then
    let top := mkNatDiv n m
    let reduced := mkNatMod top d
    let parted ← same 0 (mkNatMod d p)
    let equal (x : Expr) : M (Option Expr) := do
      if a == x then some <$> mkEqRefl (mkNatMod a p) else return ← (← linear (mkNatEq a x)).mapM (mod ·)
    -- The code writes the product `a*b` of the dividend, the normal form may write `b*a`.
    let turned := (bin? n ``HMul.hMul).map fun (x,y) => (mkNatMul y x,mkApp2 (mkConst ``Nat.mul_comm) y x)
    if let (some (x,borrow),some (n',same)) := (bin? a ``HSub.hSub,turned) then
      -- A square is the same after the turn, and the case below takes it.
      if n' != n && borrow.isAppOfArity ``EVM.flag 2 && borrow.getArg! 0 == mkNatLT (mkNatMod n' m) r then
        let c := mkNatLT (mkNatMod n m) r
        let inst := mkApp2 (mkConst ``Nat.decLt) (mkNatMod n m) r
        let borrow' := mkApp2 (mkConst ``EVM.flag) c inst
        let h := mkAppN (mkConst ``Inverse.borrow_form) #[n',n,m,r,same,borrow.getArg! 1,inst]
        let some rest ← upper (mkNatSub x borrow') v d m p rest | return none
        let F := .lam `n (mkConst ``Nat) (mkNatMod (mkNatSub x (.bvar 0)) p) .default
        return some (← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg F h)
          (mkNatEq (mkNatMod a p) (mkNatMod (mkNatSub x borrow') p))) rest)
    let low (holds : Expr → M (Option Expr)) (P : Expr → Expr) : M (Option Expr) := do
      if let some h ← holds (mkNatMod n m) then return some h
      let some (n',same) := turned | return none
      let some h ← holds (mkNatMod n' m) | return none
      let F := .lam `n (mkConst ``Nat) (P (mkNatMod (.bvar 0) m)) .default
      return some (← mkExpectedTypeHint (← mkEqMP (← mkCongrArg F same) h) (P (mkNatMod n m)))
    if let some (x,borrow) := bin? a ``HSub.hSub then
      if borrow.isAppOfArity ``EVM.flag 2 && borrow.getArg! 0 == mkNatLT (mkNatMod n m) r then
        let inst := borrow.getArg! 1
        -- A quotient of a quotient has one divisor in normal form.
        for y in [top,reduced] do
          let some same ← (if x == y then some <$> mkEqRefl x else linear (mkNatEq x y)) | continue
          let some small ← proveLe r m | return none
          let pf := if y == top then mkAppN (mkConst ``Inverse.high_flag) #[m,p,d,n,r,inst,h,small]
            else mkAppN (mkConst ``Inverse.high_reduced_flag) #[m,p,d,n,r,inst,h,parted,small]
          let F := .lam `n (mkConst ``Nat) (mkNatMod (mkNatSub (.bvar 0) borrow) p) .default
          return some (← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg F same)
            (mkNatEq (mkNatMod a p) (mkNatMod (mkNatSub y borrow) p))) pf)
    if let some le ← low (proveLe r ·) (mkNatLE r ·) then
      if let some g ← equal reduced then return some (← mkEqTrans g (C ``Inverse.high_reduced #[m,p,d,n,r,h,parted,le]))
      let some g ← (if a == top then some <$> mkEqRefl (mkNatMod a p) else do linear (goal top) (← extra top)) | return none
      return some (← mkEqTrans g (← mkEqSymm (← mod (C ``Inverse.high #[m,n,r,le]))))
    if let some lt ← low (proveLt · r) (mkNatLT · r) then
      let le ← mkExpectedTypeHint (← mkEqMPR (← mkCongrArg (.lam `n (mkConst ``Nat) (mkNatLE (.bvar 0) n) .default) h)
        (C ``Nat.mod_le #[n,d])) (mkNatLE r n)
      let some small ← proveLe r m | return none
      if let some g ← equal (mkNatSub reduced (L 1)) then
        return some (← mkEqTrans g (C ``Inverse.high_reduced_borrow #[m,p,d,n,r,h,parted,lt,small]))
      let some g ← linear (goal (mkNatSub top (L 1))) ((← extra top).push (C ``Inverse.high_pos #[m,n,r,lt,le])) | return none
      return some (← mkEqTrans g (← mkEqSymm (← mod (C ``Inverse.high_borrow #[m,n,r,lt,le,small]))))
    return none
  let top := mkNatDiv v m
  if a == top then return some (← mkEqRefl (mkNatMod a p))
  linear (goal top) (← extra top)

/-- `i*y % 2^256` for the inverse `i` of an odd number becomes a quotient. -/
def exactQuotient (e : Expr) : M (Option Simp.Result) := do
  let some (x,m) := bin? e ``HMod.hMod | return none
  unless lit? m == some EVM.modulus do return none
  let some (i,y,left) := scaled? x | return none
  -- Of a number and its inverse the smaller one is the divisor.
  unless i % 2 == 1 && 1 < i do return none
  let o := inverse i
  unless o < i do return none
  let some (p,v,d,h,q,same_,hy) ← dividend m o y | return none
  let I := L i
  let pf := C ``Inverse.exact #[m,I,L o,L p,L d,v,y,← same 1 (mkNatMod (mkNatMul (L o) I) m),
    ← same d (mkNatMul (L o) (L p)),C ``lit_lt #[L 0,L p,yes],h,hy]
  let F := .lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default
  let pf ← mkEqTrans pf (← mkCongrArg F same_)
  let pf ← if left then pure pf else mkEqTrans (← mkCongrArg F (C ``Nat.mul_comm #[y,I])) pf
  let r := mkNatMod q m
  trace[core.arith] "exact quotient by {d}: {q}"
  return some {expr := r,proof? := some (← mkExpectedTypeHint pf (mkNatEq e r))}
where
  /-- The power of two, the dividend `v`, the divisor `d`, `v % d = 0`, the quotient and its proof,
  and `y % m = v/p % m`. -/
  dividend (m : Expr) (o : Nat) (y : Expr) : M (Option (Nat × Expr × Nat × Expr × Expr × Expr × Expr)) := do
    let quotient (e : Expr) : Option (Expr × Nat) := do
      let (c,p) ← bin? e ``HDiv.hDiv
      let p ← lit? p
      guard (p != 0 && 2^p.log2 == p)
      return (c,p)
    if let some (a,b) := bin? y ``HOr.hOr then
      for (u,w,flip) in [(a,b,false),(b,a,true)] do
        let some (c,p) := quotient w | continue
        let some (v,k) := bin? c ``HMod.hMod | continue
        let some (z,k') := bin? u ``HMod.hMod | continue
        unless k == m && k' == m do continue
        let some (f,t,first) := scaled? z | continue
        unless f*p == EVM.modulus do continue
        let d := o*p
        let some (h,q,qh,rest) ← whole v (L d) | return none
        let some ha ← upper t v (L d) m (L p) rest | return none
        let n := f.log2
        let pf := C ``Inverse.join #[m,L p,v,L f,t,c,L n,C ``lit_lt #[L 0,L p,yes],
          ← same f (← mkAppM ``HPow.hPow #[L 2,L n]),← same EVM.modulus (mkNatMul (L f) (L p)),← mkEqRefl c,ha]
        -- The code may write the operands the other way round.
        let form (z : Expr) (flip : Bool) : MetaM Expr := do
          let u := mkNatMod z m
          return mkNatMod (← if flip then mkAppM ``HOr.hOr #[w,u] else mkAppM ``HOr.hOr #[u,w]) m
        let mut pf ← mkExpectedTypeHint pf (mkNatEq (← form (mkNatMul (L f) t) false) (mkNatMod (mkNatDiv v (L p)) m))
        unless first do
          let G ← withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (← form n false)
          pf ← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg G (C ``Nat.mul_comm #[t,L f]))
            (mkNatEq (← form z false) (← form (mkNatMul (L f) t) false))) pf
        if flip then
          let G := .lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default
          pf ← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg G (C ``Nat.or_comm #[w,u]))
            (mkNatEq (← form z true) (← form z false))) pf
        return some (p,v,d,h,q,qh,pf)
      return none
    -- The normal form adds the parts if it knows that they do not overlap.
    if let some (a,b) := bin? y ``HAdd.hAdd then
      for (u,w,flip) in [(a,b,false),(b,a,true)] do
        let some (c,p) := quotient w | continue
        let some (v,k) := bin? c ``HMod.hMod | continue
        unless k == m do continue
        let some (f,t,first) := scaled? u | continue
        unless f*p == EVM.modulus do continue
        let d := o*p
        let some (h,q,qh,rest) ← whole v (L d) | return none
        let some ha ← upper t v (L d) m (L p) rest | return none
        let n := f.log2
        let pf := C ``Inverse.join_sum #[m,L p,v,L f,t,c,L n,C ``lit_lt #[L 0,L p,yes],
          ← same f (← mkAppM ``HPow.hPow #[L 2,L n]),← same EVM.modulus (mkNatMul (L f) (L p)),← mkEqRefl c,ha]
        let mut pf ← mkExpectedTypeHint pf (mkNatEq (mkNatMod (mkNatAdd (mkNatMul (L f) t) w) m) (mkNatMod (mkNatDiv v (L p)) m))
        let mod (e : Expr) : MetaM Expr := mkCongrArg (.lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default) e
        unless first do
          let to ← mkCongrArg (.lam `n (mkConst ``Nat) (mkNatMod (mkNatAdd (.bvar 0) w) m) .default) (C ``Nat.mul_comm #[t,L f])
          pf ← mkEqTrans to pf
        if flip then pf ← mkEqTrans (← mod (C ``Nat.add_comm #[w,u])) pf
        return some (p,v,d,h,q,qh,← mkExpectedTypeHint pf (mkNatEq (mkNatMod y m) (mkNatMod (mkNatDiv v (L p)) m)))
    if let some (v,p) := quotient y then
      let d := o*p
      let some (h,q,qh,_) ← whole v (L d) | return none
      return some (p,v,d,h,q,qh,← mkEqRefl (mkNatMod y m))
    -- An odd divisor needs no shift, and then the high word does not occur at all.
    let v := match bin? y ``HMod.hMod with
      | some (v,k) => if k == m then v else y
      | none => y
    let some (h,q,qh,_) ← whole v (L o) | return none
    let one ← mkCongrArg (.lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default) (← mkEqSymm (C ``Nat.div_one #[v]))
    let pf ← if v == y then pure one else mkEqTrans (C ``Nat.mod_mod #[v,m]) one
    return some (1,v,o,h,q,qh,← mkExpectedTypeHint pf (mkNatEq (mkNatMod y m) (mkNatMod (mkNatDiv v (L 1)) m)))

end Hence.Core.Tactic
