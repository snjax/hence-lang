import Hence.Core.Tactic.Compare
import Hence.Core.Tactic.Rules
import Hence.Core.Tactic.Digit

/-!
The words of a product of long numbers, added up by hand, are one quotient again.

Every step of such a sum is `o + T/m`, and `T` has the next one inside. All of it is `N/K` for one polynomial `N` in the
words of the factors. With `x - m*(x/m)` for each low word `x%m` the high words cancel, if the sum is a part of one
product. It does not matter how many factors the product has, how many words these have, and whether some are the same.
-/
namespace Hence.Core.Tactic
open Lean Meta

section
variable {e o T m N N' K K' A B P Q R p q a b c d U V X Y : Nat}
theorem gather_none (e : Nat) : e = e/1 := (Nat.div_one e).symm
theorem gather_step (pos : 0 < K') (same : Nat.beq (K*m) K' = true) (h : e = o + T/m) (t : T = N/K) :
    e = (N + K'*o)/K' := by
  have same := Nat.eq_of_beq_eq_true same
  rw [h,t,Nat.div_div_eq_div_mul,same,Nat.add_mul_div_left _ _ pos,Nat.add_comm]
/-- A number from its low word and the rest, also if the low word stands in another form. -/
theorem word_whole (s : R%m = A%m) (h : Q = A/m) : R%m + m*Q = A := by rw [s,h,Nat.mod_add_div]
/-- The high part of a sum of words that stands as one quotient. -/
theorem high_whole (same : Nat.beq (K*m) K' = true) (h : R = N/K) (g : N = A) : A/K' = R/m := by
  rw [h,g,Nat.div_div_eq_div_mul,Nat.eq_of_beq_eq_true same]
theorem turned_sides (h : B = A) : p*A + q*B = p*B + q*A := by rw [h]
theorem added_sides (h : a = b) (g : c = d) : a+c = b+d := by rw [h,g]
theorem same_whole (h : N + X = N' + Y) (g : X = Y) : N = N' := by omega
theorem same_low (same : Nat.beq (K*m) K' = true) (h : N + X + K'*U = N' + Y + K'*V) (g : X = Y) : N/K%m = N'/K%m := by
  have same := Nat.eq_of_beq_eq_true same
  have e : N%K' = N'%K' := by
    rw [← Nat.add_mul_mod_self_left N K' U,← Nat.add_mul_mod_self_left N' K' V]
    exact congrArg (· % K') (by omega)
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,same,e]
theorem parted_quotient (pos : 0 < K) (h : N = R + K*o) : N/K = o + R/K := by
  rw [h,Nat.add_mul_div_left _ _ pos,Nat.add_comm]
end

namespace Gather

private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Polynomials with signs, over the atoms of `Mono`. -/
private abbrev Z := List (Int × List Nat)
private def plus (c : Int) (l : List Nat) : Z → Z
  | [] => if c = 0 then [] else [(c,l)]
  | (d,k) :: r => if k == l then (if c+d = 0 then r else (c+d,l) :: r) else (d,k) :: plus c l r
private def add (p q : Z) : Z := q.foldl (fun r (c,l) => plus c l r) p
private def mul (p q : Z) : Z :=
  p.foldl (fun r (c,l) => q.foldl (fun r (d,k) => plus (c*d) (Mono.merge l k) r) r) []
private def ofP (p : Mono.P) : Z := p.map fun (c,l) => ((c : Int),l)
private def toP (p : Z) : Mono.P := p.foldl (fun r (c,l) => Mono.insert c.toNat l r) []
private def positive (p : Z) : Mono.P := toP (p.filter (0 < ·.1))
private def negative (p : Z) : Mono.P := toP ((p.filter (·.1 < 0)).map fun (c,l) => (-c,l))

/-- `p` with `b` for the atom `i`, and `c` with `p = p' + c*(i - b)`. -/
private def subst (p : Z) (i : Nat) (b : Z) : Z × Z := Id.run do
  let mut out : Z := []
  let mut rest : Z := []
  for (c,l) in p do
    let n := l.count i
    if n = 0 then out := plus c l out; continue
    -- `x^n = b^n + (x-b)*(x^(n-1) + x^(n-2)*b + …)`
    let mut power : Z := [(c,l.filter (· != i))]
    for t in [0:n] do
      rest := add rest (mul power [(1,List.replicate (n-1-t) i)])
      power := mul power b
    out := add out power
  return (out,rest)

private partial def summands (e : Expr) : Array Expr :=
  match bin? e ``HAdd.hAdd with
  | some (a,b) => summands a ++ summands b
  | none => #[e]
private def total (es : Array Expr) : Expr :=
  match es.toList with
  | [] => L 0
  | e :: r => r.foldl mkNatAdd e

/-- The ways to write `e` as one quotient `N/K`, with proofs, for the steps `o + T/m` inside each other. -/
private partial def quotients (e : Expr) (depth : Nat) : MetaM (Array (Expr × Nat × Expr)) := do
  let mut out := #[]
  let S := summands e
  if 0 < depth then
    for i in [0:S.size] do
      let some (T,m) := bin? S[i]! ``HDiv.hDiv | continue
      let some M := lit? m | continue
      if M = 0 then continue
      let o := total (S.eraseIdxIfInBounds i)
      let some h ← Mono.equal? e (mkNatAdd o S[i]!) | continue
      for (N,K,t) in ← quotients T (depth-1) do
        if out.size ≥ 12 then break
        let K' := K*M
        out := out.push (mkNatAdd N (mkNatMul (L K') o),K',
          C ``gather_step #[e,o,T,m,N,L K,L K',C ``lit_lt #[L 0,L K',yes],yes,h,t])
  return out.push (e,1,C ``gather_none #[e])

/-- A low word among the atoms: its place, the number, the place of the high part, and `low + k*high = number`. -/
private structure Low where
  place : Nat
  number : Expr
  high : Nat
  base : Nat
  proof : Expr

/-- `r` and `e = r`, or `e%m = r%m` for `low`: the sum `e` of words as one quotient. `highPart` finds the quotient of a
number among other terms, and `same` proves `a%k = b%k`. -/
partial def gather? (highPart : Expr → Expr → Array Expr → M (Expr × Option Expr))
    (same : Expr → Expr → Expr → MetaM (Option Expr)) (e : Expr) (low : Option Nat) : M (Option (Expr × Expr)) := do
  unless (summands e).any fun t => (bin? t ``HDiv.hDiv).any fun (_,m) => (lit? m).isSome do return none
  for (N,K,h) in ← quotients e 8 do
    if K = 1 then continue
    let (n,as) ← (Mono.reify N).run #[]
    let start := n.norm
    if start.length > 60 then continue
    let mut as := as
    let mut words : Array Low := #[]
    for P in as, i in [0:as.size] do
      let some (R,m) := bin? P ``HMod.hMod | continue
      let some k := lit? m | continue
      if k < 2 then continue
      let (Q,hQ) ← highPart R m as
      let mut (A,Q,s,hQ) := (R,Q,← mkEqRefl P,← hQ.getDM (mkEqRefl Q))
      let numbers := as ++ as.filterMap fun a => (bin? a ``HMod.hMod).map (·.1)
      unless numbers.contains Q do
        if let some (q,h) ← highOfSum? R k numbers then (Q,hQ) := (q,h)
      unless numbers.contains Q do
        for q in as do
          let some (B,k') := bin? q ``HDiv.hDiv | continue
          if k' != m || B == R then continue
          let found ← match ← same m R B with
            | some s' => pure (some s')
            -- The other number can be a sum of words as well.
            | none => if (bin? B ``HAdd.hAdd).isNone then pure none else do
              let some (r,pf) ← gather? highPart same B (some k) | pure none
              let some s' ← alike m R r | pure none
              pure (some (← mkEqTrans s' (← mkEqSymm pf)))
          if let some s' := found then (A,Q,s,hQ) := (B,q,s',← mkEqRefl q); break
      let (j,as') ← (Mono.index Q).run as
      as := as'
      words := words.push {place := i, number := A, high := j, base := k, proof := C ``word_whole #[m,A,Q,R,s,hQ]}
    let K' := low.elim K (K*·)
    -- the words that go away; the others stay as they are
    let mut own := words.map (·.place)
    while !own.isEmpty do
      let mut rests : Array Z := words.map fun _ => []
      let mut p := ofP start
      let about (l : List Nat) := words.any fun w => own.contains w.place && (l.contains w.high || l.contains w.place)
      -- A term with a high word that is still there may have another number as a whole where the rest has its low word.
      for last in [false,true] do
        let (clean,todo) := if last then p.partition (!about ·.2) else ([],p)
        p := todo
        for _ in [0:3] do
          for w in words, t in [0:words.size] do
            unless own.contains w.place != last && p.any (·.2.contains w.place) do continue
            let (a,as') ← (Mono.reify w.number).run as
            as := as'
            let (p',c) := subst p w.place (add (ofP a.norm) [(-(w.base : Int),[w.high])])
            p := p'
            rests := rests.modify t (add · c)
        p := add clean p
      if p.length > 60 then break
      -- What the next word would get does not count in this one.
      let (gone,left) := if low.isSome then p.partition fun (c,_) => c % K' == 0 else ([],p)
      let bad := (words.filter fun w => own.contains w.place && left.any fun (_,l) => l.contains w.high || l.contains w.place).map (·.place)
      unless bad.isEmpty do
        own := own.filter (!bad.contains ·)
        continue
      if left.any (·.1 < 0) then break
      let build (p : Mono.P) := Mono.build as p
      let mut sides : Option (Expr × Expr × Expr) := none
      for w in words, c in rests do
        if c.isEmpty then continue
        let (u,v) := (build (positive c),build (negative c))
        let B := mkNatAdd as[w.place]! (mkNatMul (L w.base) as[w.high]!)
        let X := mkNatAdd (mkNatMul u w.number) (mkNatMul v B)
        let Y := mkNatAdd (mkNatMul u B) (mkNatMul v w.number)
        let g := C ``turned_sides #[w.number,B,u,v,w.proof]
        sides := some (match sides with
          | none => (X,Y,g)
          | some (X',Y',g') => (mkNatAdd X' X,mkNatAdd Y' Y,C ``added_sides #[X',Y',X,Y,g',g]))
      let some (X,Y,g) := sides | break
      let N' := build (toP left)
      -- `e = N'/K`, or the same for the low words
      let front (x : Expr) := low.elim x fun m => mkNatMod x (L m)
      let half (x : Expr) := front (mkNatDiv x (L K))
      let F := .lam `n (mkConst ``Nat) (front (.bvar 0)) .default
      let first ← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq (front e) (half N))
      let second ← match low with
        | none =>
          let some s ← Mono.equal? (mkNatAdd N X) (mkNatAdd N' Y) | break
          let G := .lam `n (mkConst ``Nat) (half (.bvar 0)) .default
          mkCongrArg G (C ``same_whole #[N,N',X,Y,s,g])
        | some m =>
          let over := gone.map fun (c,l) => (c/K',l)
          let (U,V) := (build (negative over),build (positive over))
          let all := mkNatMul (L K')
          let some s ← Mono.equal? (mkNatAdd (mkNatAdd N X) (all U)) (mkNatAdd (mkNatAdd N' Y) (all V)) | break
          pure (C ``same_low #[L m,N,N',L K,L K',U,V,X,Y,yes,s,g])
      let pf ← mkEqTrans first (← mkExpectedTypeHint second (mkNatEq (half N) (half N')))
      -- Whole multiples stand outside of the quotient.
      let (out,inner) := left.partition fun (c,_) => c % K == 0
      if out.isEmpty then return some (mkNatDiv N' (L K),pf)
      let o := build (toP (out.map fun (c,l) => (c/K,l)))
      let R := build (toP inner)
      let some s ← Mono.equal? N' (mkNatAdd R (mkNatMul (L K) o)) | break
      let r := mkNatAdd o (mkNatDiv R (L K))
      let parted := C ``parted_quotient #[o,N',L K,R,C ``lit_lt #[L 0,L K,yes],s]
      return some (r,← mkEqTrans pf (← mkExpectedTypeHint (← mkCongrArg F parted) (mkNatEq (half N') (front r))))
  return none
where
  /-- `R/k` among the numbers, with a proof, for a sum `R` that is a quotient itself. -/
  highOfSum? (R : Expr) (k : Nat) (numbers : Array Expr) : MetaM (Option (Expr × Expr)) := do
    if (bin? R ``HAdd.hAdd).isNone then return none
    for (N,K,h) in ← quotients R 8 do
      if K = 1 then continue
      for q in numbers do
        let some (U,d) := bin? q ``HDiv.hDiv | continue
        unless lit? d == some (K*k) do continue
        let some g ← Mono.equal? N U | continue
        return some (q,← mkExpectedTypeHint (C ``high_whole #[L k,N,L K,d,U,R,yes,h,g]) (mkNatEq q (mkNatDiv R (L k))))
    return none
  /-- `a%m = b%m`. Two quotients may have their products in another order. -/
  alike (m a b : Expr) : MetaM (Option Expr) := do
    if let some h ← same m a b then return some h
    let (some (u,d),some (v,d')) := (bin? a ``HDiv.hDiv,bin? b ``HDiv.hDiv) | return none
    unless d == d' do return none
    let some h ← Mono.equal? u v | return none
    let F := .lam `n (mkConst ``Nat) (mkNatMod (mkNatDiv (.bvar 0) d) m) .default
    return some (← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq (mkNatMod a m) (mkNatMod b m)))

end Gather
end Hence.Core.Tactic
