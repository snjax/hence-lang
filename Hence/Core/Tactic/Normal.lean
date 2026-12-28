import Hence.Core.Tactic.Compare
import Hence.Core.Tactic.Rules
import Hence.Core.Tactic.Digit
import Hence.Core.Tactic.Cut
import Hence.Core.Tactic.Less
import Hence.Core.Tactic.Rest
import Hence.Core.Tactic.Positive
import Hence.Core.Tactic.Share
import Hence.Core.Tactic.Gather

/-! Normal form of facts and goals, and the table of facts. -/
namespace Hence.Core.Tactic
open Lean Meta EVM

private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

/-- `a < b` as a proof of `a+1 ≤ b`. -/
def proveLt (a b : Expr) : M (Option Expr) := do
  if let some (A,p) ← hi a then
    let (B,q) ← lo b
    if A < B then
      return some (C ``Nat.lt_of_lt_of_le #[a,L B,b,C ``lt_of_hi #[L B,a,L A,p,yes],q])
  proveLe (mkNatAdd a (L 1)) b

private def two (n : Nat) : Option Nat := if n = 2^n.log2 then some n.log2 else none

/-- `n = 2^k-1`. -/
private def mask? (n : Nat) : Option Nat := if n = 0 then none else two (n+1)

/-- `n` clears `b` bits at offset `s` of a 256-bit word. -/
private def hole? (n : Nat) : Option (Nat × Nat) := Id.run do
  if n ≥ 2^256 then return none
  let gap := 2^256-1-n
  if gap = 0 then return none
  let s := (gap &&& (2^300-gap)).log2
  let some b := mask? (gap >>> s) | return none
  if gap = (2^b-1)*2^s then some (s,b) else none

private def done (e pf : Expr) : M (Option Simp.Result) := return some {expr := e, proof? := pf}

/-- The greatest `s` for which the coefficients show that every term of the sum is a multiple of `2^s`. -/
private partial def lowest (y : Expr) : Option Nat := do
  if let some (a,b) := bin? y ``HAdd.hAdd then return min (← lowest a) (← lowest b)
  let n ← match lit? y with
    | some n => pure n
    | none => do lit? (← bin? y ``HMul.hMul).2
  if n = 0 then none else return (n &&& (2^(n.log2+1)-n)).log2

/-- The proof that `y % 2^s = 0`, for an `s` up to `lowest y`. -/
private partial def above (s : Nat) (y : Expr) : Expr :=
  if let some (a,b) := bin? y ``HAdd.hAdd then C ``add_above #[a,b,L s,above s a,above s b]
  else if let some (z,k) := bin? y ``HMul.hMul then C ``mul_above #[k,z,L s,yes]
  else C ``lit_above #[y,L s,yes]

private def flag? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.const ``EVM.flag _) p) d => some (p,d)
  | _ => none

/-- Carries and quotients by a number, and sums of them. -/
private partial def upper (e : Expr) : Bool := match bin? e ``HAdd.hAdd with
  | some (x,y) => upper x && upper y
  | none => (flag? e).isSome || (bin? e ``HDiv.hDiv).any (lit? ·.2 |>.isSome)

def modulusPred (k : Expr) : Bool :=
  match bin? k ``HSub.hSub with
  | some (a,b) => lit? a == some EVM.modulus && lit? b == some 1
  | none => false

/-- `x%m = x'%m` where `x'` has no reduction modulo `m` in its sums and products, and no number from `m` on: a
difference with nothing subtracted leaves `a+m`. -/
partial def strip (m x : Expr) : MetaM (Option (Expr × Expr)) := do
  let refl (x : Expr) := mkEqRefl (mkNatMod x m)
  if let (some k,some n) := (lit? x,lit? m) then
    unless 0 < n && n ≤ k do return none
    return some (L (k%n),C ``mod_lit #[m,x,L (k%n),yes])
  if let some (y,k) := bin? x ``HMod.hMod then
    unless k == m do return none
    match ← strip m y with
    | some (y',p) => return some (y',C ``mod_drop #[m,y,y',p])
    | none => return some (y,C ``low_low #[m,y])
  for (op,rule,mk) in [(``HAdd.hAdd,``mod_add,mkNatAdd),(``HMul.hMul,``mod_mul,mkNatMul)] do
    if let some (a,b) := bin? x op then
      let (p,q) := (← strip m a,← strip m b)
      if p.isNone && q.isNone then return none
      let (a',p) ← match p with | some r => pure r | none => pure (a,← refl a)
      let (b',q) ← match q with | some r => pure r | none => pure (b,← refl b)
      return some (mk a' b',C rule #[m,a,b,a',b',p,q])
  return none

/-- A product with a capped factor, such as `u * if K < x then K else x`. -/
private partial def capFactor (e : Expr) : Bool := match bin? e ``HMul.hMul, e with
  | some (x,y), _ => capFactor x || capFactor y
  | none, .app (.app (.app (.app (.app (.const ``ite _) _) c) _) a) b => capped c a b
  | none, _ => false

/-- `e < m` for a number `m` by the bounds alone. A product with a cap gets the bound of the cap also where the attempt
does without caps: if the product keeps its `% 2^256`, so does every divisor that has it as a part. -/
def under (e m : Expr) : M (Option Expr) := do
  let some M := lit? m | return none
  let below (r : Option (Nat × Expr)) : Option Expr := do
    let (A,p) ← r
    if A < M then some (C ``lt_of_hi #[m,e,L A,p,yes]) else none
  if let some h := below (← hi e) then return some h
  unless (bin? e ``HMul.hMul).isSome && capFactor e do return none
  let known := (← get).hi
  modify ({· with hi := {}})
  let r ← withOptions (Verify.hence.core.caps.set · true) <| hi e
  modify ({· with hi := known})
  return below r

/-- The normal form of `A/m`, with a proof that it is `A/m` if they differ: `W/K/m` is `W/(K*m)`. -/
def quotientOf (A m : Expr) : Expr × Option Expr := Id.run do
  if let (some (W,k),some M) := (bin? A ``HDiv.hDiv,lit? m) then
    if let some K := lit? k then
      let n := L (K*M)
      return (mkNatDiv W n,some (C ``quotient_twice #[W,k,m,n,yes]))
  return (mkNatDiv A m,none)

theorem less_of_same {q h m : Nat} (e : q = h) (lt : q < m) : h < m := e ▸ lt

/-- A proof of `q = A/m`, in whatever form `q` is written. A part of a quotient is one quotient by a product. -/
def isPart? (q A m : Expr) : M (Option Expr) := do
  let (n,h) := quotientOf A m
  if q == n then return some (← h.getDM (mkEqRefl q))
  if q == mkNatDiv A m then return some (← mkEqRefl q)
  if let some h ← quotientPart? q A m then return some h
  -- The same sum can stand in another order there.
  let some (B,k) := bin? q ``HDiv.hDiv | return none
  unless k == m do return none
  let some h ← Mono.equal? B A | return none
  let part := .lam `n (mkConst ``Nat) (mkNatDiv (.bvar 0) m) .default
  return some (← mkExpectedTypeHint (← mkCongrArg part h) (mkNatEq q (mkNatDiv A m)))

/-- `x%m = (a-b)/k%m` for `x = m+p-q-t`, where `p` and `q` are the words of `a` and `b` above `k` and `t` is the borrow of
the parts below, as a test or as the number one if it is known. For a word `b` it is `m+p-t`. The test says which numbers
these are, so their upper words can have any form, such as that of a part of a quotient. -/
def upperWord (m x : Expr) : M (Option (Expr × Expr)) := do
  let some (y,t) := bin? x ``HSub.hSub | return none
  unless lit? t == some 1 || (flag? t).isSome do return none
  let plus (z : Expr) : Option (Expr × Expr) := do
    let (u,v) ← bin? z ``HAdd.hAdd
    if u == m then return (v,← refl? z) else if v == m then return (u,C ``Nat.add_comm #[u,v]) else none
  let reduced (p : Expr) : Expr × Bool := match bin? p ``HMod.hMod with
    | some (r,k) => if k == m then (r,true) else (p,false)
    | none => (p,false)
  let word := C ``lit_lt #[L 0,m,yes]
  let done (r pf : Expr) := return some (r,← mkExpectedTypeHint pf (mkNatEq (mkNatMod x m) (mkNatMod r m)))
  -- `p%m = a/k%m`
  let above (p a k : Expr) : M (Option Expr) := do
    let (r,cut) := reduced p
    let some h ← isPart? r a k | return none
    let F := .lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default
    let h ← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq (mkNatMod r m) (mkNatMod (mkNatDiv a k) m))
    if cut then return some (← mkEqTrans (C ``low_low #[m,r]) h) else return some h
  if let some (p,hz) := plus y then
    let some (c,_) := flag? t | return none
    let some (l,b) := rel? c ``LT.lt | return none
    let some (a,k) := bin? l ``HMod.hMod | return none
    let some small ← under b k | return none
    let some hp ← above p a k | return none
    let some le ← proveLe b a | return none
    return ← done (mkNatDiv (mkNatSub a b) k)
      (C ``upper_word_small #[m,k,a,b,p,t,y,small,word,hz,hp,le,← mkEqRefl t])
  let some (z,q) := bin? y ``HSub.hSub | return none
  let some (p,hz) := plus z | return none
  let (a,b,k) ← match flag? t with
    | some (c,_) =>
      let some (l,r) := rel? c ``LT.lt | return none
      let (some (a,k),some (b,k')) := (bin? l ``HMod.hMod,bin? r ``HMod.hMod) | return none
      unless k == k' do return none
      pure (a,b,k)
    | none =>
      let (some (a,k),some (b,k')) := (bin? (reduced p).1 ``HDiv.hDiv,bin? (reduced q).1 ``HDiv.hDiv) | return none
      unless k == k' do return none
      pure (a,b,k)
  unless (lit? k).any (0 < ·) do return none
  let some hp ← above p a k | return none
  let some hq ← above q b k | return none
  let ht ← if (flag? t).isSome then mkEqRefl t else do
    let some lt ← proveLt (mkNatMod a k) (mkNatMod b k) | return none
    mkAppM ``borrows #[lt]
  let some le ← proveLe b a | return none
  let hq ← if (reduced q).2 then mkEqTrans (← mkEqSymm (C ``low_low #[m,(reduced q).1])) hq else do
    let some lt ← under q m | return none
    mkEqTrans (← mkEqSymm (C ``Nat.mod_eq_of_lt #[q,m,lt])) hq
  done (mkNatDiv (mkNatSub a b) k) (C ``upper_word #[m,k,a,b,p,q,t,z,C ``lit_lt #[L 0,k,yes],word,hz,hp,hq,le,ht])
where refl? (z : Expr) : Option Expr := some (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) z)

theorem wraps_sub {m s a b : Nat} (le : b ≤ a) : (m*s+a-b)%m = (a-b)%m := by
  rw [Nat.add_sub_assoc le,Nat.mul_add_mod]
theorem wraps_sub_right {m s a b : Nat} (le : b ≤ a) : (s*m+a-b)%m = (a-b)%m := by rw [Nat.mul_comm]; exact wraps_sub le
theorem wraps_sub_after {m s a b : Nat} (le : b ≤ a) : (a+m*s-b)%m = (a-b)%m := by rw [Nat.add_comm]; exact wraps_sub le
theorem wraps_sub_after_right {m s a b : Nat} (le : b ≤ a) : (a+s*m-b)%m = (a-b)%m := by
  rw [Nat.add_comm]; exact wraps_sub_right le

/-- `x%m = x'%m` where factors and summands `a+m-b` with `b ≤ a` have become `a-b`. The reduction of such a
difference is dropped under an outer one, so the rule for `(a+m-b)%m` does not see it there. -/
partial def borrowless (m x : Expr) (part := false) : M (Option (Expr × Expr)) := do
  let refl (x : Expr) := mkEqRefl (mkNatMod x m)
  for (op,rule,mk) in [(``HAdd.hAdd,``mod_add,mkNatAdd),(``HMul.hMul,``mod_mul,mkNatMul)] do
    if let some (a,b) := bin? x op then
      let (p,q) := (← borrowless m a true,← borrowless m b true)
      if p.isNone && q.isNone then return none
      let (a',p) ← match p with | some r => pure r | none => pure (a,← refl a)
      let (b',q) ← match q with | some r => pure r | none => pure (b,← refl b)
      return some (mk a' b',C rule #[m,a,b,a',b',p,q])
  if let some r ← upperWord m x then return r
  -- a word that was added against a wrap and then multiplied with the rest of its factor
  if (← get).shares then
    if let some (y,b) := bin? x ``HSub.hSub then
      if let some (u,v) := bin? y ``HAdd.hAdd then
        for (w,a,flip) in [(u,v,false),(v,u,true)] do
          let some (c,s) := bin? w ``HMul.hMul | continue
          let some (s,right) := if c == m then some (s,false) else if s == m then some (c,true) else none | continue
          let some le ← proveLe b a | continue
          let rule := match flip,right with
            | false,false => ``wraps_sub | false,true => ``wraps_sub_right
            | true,false => ``wraps_sub_after | true,true => ``wraps_sub_after_right
          return some (mkNatSub a b,C rule #[m,s,a,b,le])
  unless part do return none
  let some (y,b) := bin? x ``HSub.hSub | return none
  let some (a,w) := bin? y ``HAdd.hAdd | return none
  let (a,rule) ← if w == m then pure (a,``wrap_sub) else if a == m then pure (w,``wrap_sub') else return none
  if let some le ← proveLe b a then return some (mkNatSub a b,C rule #[m,a,b,le])
  -- the low word of a longer number: `b` can be larger than it, but not larger than the number
  unless (← get).shares && rule == ``wrap_sub do return none
  let some (A,k) := bin? a ``HMod.hMod | return none
  unless k == m do return none
  let some small ← under b m | return none
  let some le ← proveLe b A | return none
  return some (mkNatSub A b,C ``low_difference #[m,A,b,le,C ``Nat.le_of_lt #[b,m,small]])

/-- `a*b%m = n%m` for equal polynomials, also when one side is already free of inner
reductions. -/
private def sameLow (m a b n : Expr) : MetaM (Option Expr) := congruent? m (mkNatMul a b) n
where congruent? (m ab n : Expr) : MetaM (Option Expr) := do
  if ab == n then return some (← mkEqRefl (mkNatMod ab m))
  let bare (x : Expr) : MetaM (Expr × Expr) := do
    return (← strip m x).getD (x,← mkEqRefl (mkNatMod x m))
  let ((x,p),(y,q)) := (← bare ab,← bare n)
  let some e ← Mono.equal? x y | return none
  let same ← mkExpectedTypeHint (C ``mod_eq_of_eq #[m,x,y,e]) (mkNatEq (mkNatMod x m) (mkNatMod y m))
  return some (← mkEqTrans p (← mkEqTrans same (← mkEqSymm q)))

/-- The high half of a product as computed with MULMOD: the factors, the low half and why
it is one. -/
def high? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some (x,m) := bin? e ``HMod.hMod | return none
  unless lit? m == some EVM.modulus do return none
  let some (x,f) := bin? x ``HSub.hSub | return none
  let some (x,_) := bin? x ``HAdd.hAdd | return none
  let some (p,_) := flag? f | return none
  let some (mm,lo) := rel? p ``LT.lt | return none
  let some (n,k) := bin? mm ``HMod.hMod | return none
  unless lit? k == some (EVM.modulus-1) || modulusPred k do return none
  let some (n',k') := bin? lo ``HMod.hMod | return none
  unless lit? k' == some EVM.modulus do return none
  let some (a,b) := bin? n ``HMul.hMul | return none
  let some same ← sameLow k' a b n' | return none
  let some (y,_) := bin? x ``HMod.hMod | return none
  let some (y,l) := bin? y ``HSub.hSub | return none
  let some (y,_) := bin? y ``HAdd.hAdd | return none
  unless l == lo && y == mm do return none
  return some (a,b,lo,same)

/-- The high word of a product, once both factors are words. -/
def highHalf (e : Expr) : M (Option Simp.Result) := do
  let some (a,b,lo,same) ← high? e | return none
  let some p ← under a (L EVM.modulus) | return none
  let some q ← under b (L EVM.modulus) | return none
  let r := mkNatDiv (mkNatMul a b) (L EVM.modulus)
  return some {expr := r, proof? := ← mkExpectedTypeHint (C ``word_high' #[a,b,lo,p,q,same]) (mkNatEq e r)}

/-- Two words are the same if their difference is zero. -/
theorem same_words {m a b : Nat} (ha : a < m) (hb : b < m) : (a = b) = ((a+m-b)%m = 0) := by
  apply propext
  constructor
  · rintro rfl; rw [Nat.add_sub_cancel_left,Nat.mod_self]
  · intro h
    by_cases le : b ≤ a
    · rw [show a+m-b = a-b+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega

/-- The test whether a product is a word, written as an equation: the high word is a difference less a borrow, and
the code compares the difference with the borrow. Without this rule the borrow stays, and a search takes its two
cases apart although no goal asks for them. -/
def highEquals (e a b : Expr) : M (Option Simp.Result) := do
  let m := L EVM.modulus
  for (x,y) in [(a,b),(b,a)] do
    if (flag? y).isNone then continue
    let some r ← highHalf (mkNatMod (mkNatSub (mkNatAdd x m) y) m) | continue
    let some p ← under x m | return none
    let some q ← under y m | return none
    let z := mkNatEq r.expr (L 0)
    let F := .lam `n (mkConst ``Nat) (mkNatEq (.bvar 0) (L 0)) .default
    let pf ← mkEqTrans (C ``same_words #[m,x,y,p,q]) (← mkCongrArg F (← r.getProof))
    let pf ← if x == a then pure pf else
      mkEqTrans (mkApp3 (mkConst ``propext) e (mkNatEq x y) (mkApp3 (mkConst ``eq_comm [1]) (mkConst ``Nat) a b)) pf
    return some {expr := z, proof? := ← mkExpectedTypeHint pf (← mkEq e z)}
  return none

/-- Remembers a bound that needed the solver, for the bounds of larger terms. -/
def noteBound (x m lt : Expr) : M Unit := do
  let some M := lit? m | return
  if M = 0 || (← hi x).any (·.1 < M) then return
  let pf ← mkExpectedTypeHint (C ``pred_hi #[x,m,L (M-1),lt,yes]) (mkNatLE x (L (M-1)))
  modify fun s => {s with
    facts := s.facts.push pf, hi := {}, lo := {}
    above := s.above.insert x ((s.above.getD x #[]).push (L (M-1),pf))}

/-- Remembers that a difference is positive, if that can be proved. -/
def notePositive (a b : Expr) : M Unit := do
  let d := mkNatSub a b
  if 0 < (← lo d).1 then return
  if let some lt ← proveLt b a then
    let pf ← mkExpectedTypeHint (C ``Nat.sub_pos_of_lt #[b,a,lt]) (mkNatLE (L 1) d)
    modify fun s => {s with
      facts := s.facts.push pf, hi := {}, lo := {}
      below := s.below.insert d ((s.below.getD d #[]).push (L 1,pf))}

/-- Settles the sign of the differences in a term. The rules for products need it, and the linear
solver has no cases to distinguish then. -/
def orderDifferences (t : Expr) : M Unit := do
  for d in (heads (fun e => (bin? e ``HSub.hSub).isSome) t).toArray do
    if d.hasLooseBVars then continue
    let some (a,b) := bin? d ``HSub.hSub | continue
    notePositive a b
    if (← quickLe b a).isSome then continue
    if let some le ← proveLe b a then
      modify fun s => {s with
        facts := s.facts.push le, hi := {}, lo := {}
        below := s.below.insert a ((s.below.getD a #[]).push (b,le))
        above := s.above.insert b ((s.above.getD b #[]).push (a,le))}

/-- A word of a difference of two numbers held in limbs: `x - flag borrow` modulo `m`, where the
borrow comes from the parts below `k`. The number can be a quotient, whose parts have a form of their own. -/
def partDifference (x b m : Expr) : M (Option Simp.Result) := do
  let some (p,_) := flag? b | return none
  -- the borrow of a number less one is often a test for zero
  let one := (eq? p).any fun (_,z) => lit? z == some 0
  let some (u,v) := if one then (eq? p).map (·.1,L 1) else rel? p ``LT.lt | return none
  let some (A,k) := bin? u ``HMod.hMod | return none
  let some K := lit? k | return none
  if K = 0 then return none
  let high := mkNatDiv A k
  let (diff,reduced) := match bin? x ``HMod.hMod with
    | some (y,n) => if n == m then (y,true) else (x,false)
    | none => (x,false)
  let word := C ``lit_lt #[L 0,m,yes]
  -- `same : diff = parts`, and the rules speak about `parts`
  let (B,name,args,parts,same) ← if let some same ← isPart? diff A k then
      if one then do
        unless 1 < K do return none
        let some le ← proveLe v A | return none
        pure (v,if reduced then ``sub_part_one else ``sub_part_one_top,#[m,k,A,word,C ``lit_lt #[v,k,yes],le],high,same)
      else do
        let some small ← under v k | return none
        let some le ← proveLe v A | return none
        pure (v,if reduced then ``sub_part_small else ``sub_part_small_top,#[m,k,A,v,word,small,le],high,same)
    else do
      if one then return none
      let some (B,k') := bin? v ``HMod.hMod | return none
      unless k == k' do return none
      let some (p,q) := bin? diff ``HSub.hSub | return none
      let (some hp,some hq) := (← isPart? p A k,← isPart? q B k) | return none
      let some le ← proveLe B A | return none
      let same ← mkCongr (← mkCongrArg (mkConst ``Nat.sub) hp) hq
      pure (B,if reduced then ``sub_part else ``sub_part_top,#[m,k,A,B,C ``lit_lt #[L 0,k,yes],word,le],
        mkNatSub high (mkNatDiv B k),same)
  let same ← mkExpectedTypeHint same (mkNatEq diff parts)
  let r := mkNatMod (mkNatDiv (mkNatSub A B) k) m
  let pf ← if reduced then pure (C name args) else do
    let some lt ← under diff m | return none
    pure (C name (args.push (C ``less_of_same #[diff,parts,m,same,lt])))
  if diff == parts then return ← done r pf
  let whole (n : Expr) := mkNatMod (mkNatSub (mkNatAdd (if reduced then mkNatMod n m else n) m) b) m
  let F := .lam `n (mkConst ``Nat) (whole (.bvar 0)) .default
  let turned ← mkExpectedTypeHint (← mkCongrArg F same) (mkNatEq (whole diff) (whole parts))
  done r (← mkEqTrans turned (← mkExpectedTypeHint pf (mkNatEq (whole parts) r)))

private partial def summands (e : Expr) : Array Expr :=
  match bin? e ``HAdd.hAdd with
  | some (a,b) => summands a ++ summands b
  | none => #[e]
private def total (es : Array Expr) : Expr :=
  match es.toList with
  | [] => L 0
  | e :: r => r.foldl mkNatAdd e

/-- `(r + a*K + b*(n*K))/K = a + b*n` with `r < K`: the fields of a word above a bit. -/
private def multiples? (x : Expr) (K : Nat) : M (Option (Expr × Expr)) := do
  if (bin? x ``HAdd.hAdd).isNone then return none
  let mut (rest,out) := (#[],#[])
  for t in summands x do
    let part := match lit? t with
      | some n => if 0 < n && n % K = 0 then some (L (n/K)) else none
      | none => do
        let (a,b) ← bin? t ``HMul.hMul
        let (z,n) ← (lit? b).map (a,·) <|> (lit? a).map (b,·)
        if 0 < n && n % K = 0 then some (if n = K then z else mkNatMul z (L (n/K))) else none
    match part with
    | some p => out := out.push p
    | none => rest := rest.push t
  if out.isEmpty || rest.isEmpty then return none
  let (R,o) := (total rest,total out)
  let some small ← under R (L K) | return none
  let some h ← Mono.equal? x (mkNatAdd R (mkNatMul (L K) o)) | return none
  return some (o,C ``multiples_div #[L K,x,R,o,small,h])

theorem high_quotient {W k K m : Nat} (h : K = k*m) : W/K = W/k/m := by rw [h,Nat.div_div_eq_div_mul]

/-- The quotient `A/m` as the terms `rest` write it, with a proof that it is `A/m` if they differ. A sum of
powers stands expanded in a remainder and as a product in a quotient. For `A = W/k` it is `W/(k*m)`, also with
an unknown number in `k`. -/
private def highPart (A m : Expr) (rest : Array Expr) : M (Expr × Option Expr) := do
  let r := quotientOf A m
  if r.2.isSome then return r
  let as ← rest.foldlM (fun (as : Array Expr) t => return as ++ (← Mono.atomsOf t)) #[]
  if as.contains r.1 then return r
  for q in as do
    if let some h ← quotientPart? q A m then return (q,some h)
    let some (B,k) := bin? q ``HDiv.hDiv | continue
    unless k == m do continue
    let some h ← Mono.equal? B A | continue
    let half := .lam `n (mkConst ``Nat) (mkNatDiv (.bvar 0) m) .default
    return (q,some (← mkExpectedTypeHint (← mkCongrArg half h) (mkNatEq q r.1)))
  if let some (W,k) := bin? A ``HDiv.hDiv then
    for q in as do
      let some (W',K) := bin? q ``HDiv.hDiv | continue
      unless W' == W do continue
      let some h ← Mono.equal? K (mkNatMul k m) | continue
      return (q,some (← mkExpectedTypeHint (C ``high_quotient #[W,k,K,m,h]) (mkNatEq q r.1)))
  return r

/-- `(… + A%m*w)/m + A/m*w` is `(… + A*w)/m`: the parts of a number meet again. -/
def recompose (e : Expr) : M (Option Simp.Result) := do
  let S := summands e
  -- `K*(V/m) + w*(V%m)` with `K = w*m`: the middle and the upper word of a number in three words have such a factor.
  for i in [0:S.size] do
    let some (w,low) := times? S[i]! | continue
    let some (V,m) := bin? low ``HMod.hMod | continue
    let some M := lit? m | continue
    for (t,j) in S.zipIdx do
      let some (K,q) := times? t | continue
      let some (W,k) := bin? q ``HDiv.hDiv | continue
      unless i != j && K = w*M do continue
      unless (if k == m then W == V else (bin? V ``HDiv.hDiv).any fun (U,l) =>
        W == U && (lit? l).any fun l => lit? k == some (l*M)) do continue
      let r := total (#[mkNatMul (L w) V] ++ (S.zipIdx.filter fun (_,k) => k != i && k != j).map (·.1))
      if let some p ← omega? [] (mkNatEq e r) then return ← done r p
  -- `m*(V/m) + V%m`
  for i in [0:S.size] do
    let some (V,m) := bin? S[i]! ``HMod.hMod | continue
    if (lit? m).isNone then continue
    -- The normal form of `W/k/m` is `W/(k*m)`.
    let q := match bin? V ``HDiv.hDiv, lit? m with
      | some (W,k), some M => match lit? k with
        | some K => mkNatDiv W (L (K*M))
        | none => mkNatDiv V m
      | _, _ => mkNatDiv V m
    let without (j : Nat) := total (#[V] ++ (S.zipIdx.filter fun (_,k) => k != i && k != j).map (·.1))
    if let some j := S.findIdx? fun t => t == mkNatMul m q || t == mkNatMul q m then
      let r := without j
      if let some p ← omega? [] (mkNatEq e r) then return ← done r p
    -- The high part may come from the same number in another order.
    else for (t,j) in S.zipIdx do
      let some (a,b) := bin? t ``HMul.hMul | continue
      let some (W,k) := bin? (if a == m then b else a) ``HDiv.hDiv | continue
      unless a == m || b == m do continue
      let some h ← (if k == m then Mono.equal? W V else match bin? V ``HDiv.hDiv, bin? q ``HDiv.hDiv with
        | some (U,_), some (_,d) => if k == d then Mono.equal? W U else pure none
        | _, _ => pure none) | continue
      let r := without j
      if let some p ← omega? [h] (mkNatEq e r) then return ← done r p
  for i in [0:S.size] do
    let some (T,m) := bin? S[i]! ``HDiv.hDiv | continue
    let some M := lit? m | continue
    if M = 0 then continue
    let rest := S.eraseIdxIfInBounds i
    for P in ← Mono.atomsOf T do
      let some (A,k) := bin? P ``HMod.hMod | continue
      unless k == m do continue
      let Q := mkNatDiv A m
      let mut e := e
      let mut start := none
      let mut rest := rest
      if let (Q',some h) ← highPart A m rest then
        let e' := Mono.swap Q' Q e
        if e' != e then
          start := some (← mkCongrArg (.lam `n (mkConst ``Nat) (Mono.swap Q' (.bvar 0) e) .default) h)
          start ← start.mapM (mkExpectedTypeHint · (mkNatEq e e'))
          rest := rest.map (Mono.swap Q' Q)
          e := e'
      let mut high : Array Expr := #[]
      let mut others : Array Expr := #[]
      for t in rest do
        if (← Mono.atomsOf t).contains Q then high := high.push t else others := others.push t
      if high.isEmpty then continue
      let r := total high
      let F := .lam `n (mkConst ``Nat) (Mono.swap P (.bvar 0) T) .default
      let whole := mkNatAdd P (mkNatMul m Q)
      let some p ← Mono.equal? (mkNatAdd T (mkNatMul m r)) (Mono.swap P whole T) | continue
      let front := mkNatAdd S[i]! r
      let mut new := mkNatDiv (Mono.swap P A T) m
      let mut p ← mkExpectedTypeHint (C ``join #[m,T,r,A,F,C ``lit_lt #[L 0,m,yes],p]) (mkNatEq front new)
      let mut before := front
      unless others.isEmpty do
        let o := total others
        let add := .lam `n (mkConst ``Nat) (mkNatAdd (.bvar 0) o) .default
        p ← mkExpectedTypeHint (← mkCongrArg add p) (mkNatEq (mkNatAdd front o) (mkNatAdd new o))
        before := mkNatAdd front o
        new := mkNatAdd new o
      let some q ← Mono.equal? e before | continue
      p ← mkEqTrans q p
      if let some h := start then p ← mkEqTrans h p
      return ← done new p
  joinBoth S
where
  /-- A product with a literal factor. -/
  times? (t : Expr) : Option (Nat × Expr) := do
    let (a,b) ← bin? t ``HMul.hMul
    match lit? a, lit? b with
    | some w, none => return (w,b)
    | none, some w => return (w,a)
    | _, _ => none
  /-- `A%m*(B%m)/m + B*(A/m) + A*(B/m)`: two numbers with an upper part are multiplied. -/
  joinBoth (S : Array Expr) : M (Option Simp.Result) := do
    for i in [0:S.size] do
      let some (T,m) := bin? S[i]! ``HDiv.hDiv | continue
      let some M := lit? m | continue
      if M = 0 then continue
      let ts := summands T
      for k in [0:ts.size] do
        let lows := (← Mono.atomsOf ts[k]!).filter fun P => (bin? P ``HMod.hMod).any (·.2 == m)
        let #[P,Q] := lows | continue
        let (some (A,_),some (B,_)) := (bin? P ``HMod.hMod,bin? Q ``HMod.hMod) | continue
        let some c := factor ts[k]! P Q | continue
        let (A',B') := (quotientOf A m,quotientOf B m)
        if A'.2.isSome || B'.2.isSome then continue
        let mut high := #[]
        let mut others := #[]
        for t in S.eraseIdxIfInBounds i do
          let as ← Mono.atomsOf t
          if as.contains A'.1 || as.contains B'.1 then high := high.push t else others := others.push t
        if high.size < 2 then continue
        let t := total (ts.eraseIdxIfInBounds k)
        let r := total high
        let some h ← Mono.equal? T (mkNatAdd (mkNatMul c (mkNatMul P Q)) t) | continue
        let some k ← Mono.equal? r (mkNatMul c (mkNatAdd (mkNatMul B A'.1) (mkNatMul A B'.1))) | continue
        let front := mkNatAdd S[i]! r
        let new := mkNatAdd (mkNatDiv (mkNatAdd (mkNatMul c (mkNatMul A B)) t) m) (mkNatMul c (mkNatMul m (mkNatMul A'.1 B'.1)))
        let p ← mkExpectedTypeHint (C ``join_both #[m,A,B,c,t,T,r,C ``lit_lt #[L 0,m,yes],h,k]) (mkNatEq front new)
        let o := total others
        let some q ← Mono.equal? e (mkNatAdd front o) | continue
        let add := .lam `n (mkConst ``Nat) (mkNatAdd (.bvar 0) o) .default
        return ← done (mkNatAdd new o) (← mkEqTrans q (← mkCongrArg add p))
    return none
  /-- The literal factor next to `P*Q`. -/
  factor (t P Q : Expr) : Option Expr :=
    if t == mkNatMul P Q || t == mkNatMul Q P then some (L 1) else do
      let (a,b) ← bin? t ``HMul.hMul
      guard ((lit? a).isSome && (b == mkNatMul P Q || b == mkNatMul Q P))
      return a

/-- A proof of `a%m = b%m`, if the two are the same without the reductions modulo `m` in their parts. -/
private def sameResidue? (m a b : Expr) : MetaM (Option Expr) := do
  let bare (x : Expr) : MetaM (Expr × Expr) := return (← strip m x).getD (x,← mkEqRefl (mkNatMod x m))
  let ((a',p),(b',q)) := (← bare a,← bare b)
  let some h ← Mono.equal? a' b' | return none
  let F := .lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default
  mkEqTrans p (← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq (mkNatMod a' m) (mkNatMod b' m))) (← mkEqSymm q))

/-- The same for parts with a common factor: `w*(T/m) + w*(A/m)*u` where `T` has the part `A%m*u`.
The dividend `A` may be written in another way there, such as a product or its expansion. -/
def rejoin (e : Expr) : M (Option Simp.Result) := do
  let atoms ← Mono.atomsOf e
  for H in atoms do
    let some (T,m) := bin? H ``HDiv.hDiv | continue
    let some M := lit? m | continue
    if M = 0 then continue
    for P in ← Mono.atomsOf T do
      let some (A,k) := bin? P ``HMod.hMod | continue
      unless k == m do continue
      let Q := mkNatDiv A m
      let mut e' := e
      let mut start := none
      unless atoms.contains Q do
        for X in atoms do
          if start.isSome || X == H then continue
          let some (B,k) := bin? X ``HDiv.hDiv | continue
          unless k == m do continue
          let some h ← Mono.equal? B A | continue
          e' := Mono.swap X Q e
          let F := .lam `n (mkConst ``Nat) (Mono.swap X (mkNatDiv (.bvar 0) m) e) .default
          start := some (← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq e e'))
        if start.isNone then continue
      let some u := (← Mono.cofactors T P)[0]? | continue
      let r := if lit? u == some 1 then Q else mkNatMul u Q
      for w in ← Mono.cofactors e' H do
        let one := lit? w == some 1
        let times (x : Expr) := if one then x else mkNatMul w x
        let front := mkNatAdd H r
        let some o ← Mono.minus? e' (times front) | continue
        let rest (x : Expr) := if lit? o == some 0 then x else mkNatAdd x o
        let F := .lam `n (mkConst ``Nat) (Mono.swap P (.bvar 0) T) .default
        let whole := mkNatAdd P (mkNatMul m Q)
        let some p ← Mono.equal? (mkNatAdd T (mkNatMul m r)) (Mono.swap P whole T) | continue
        let new := mkNatDiv (Mono.swap P A T) m
        let p ← mkExpectedTypeHint (C ``join #[m,T,r,A,F,C ``lit_lt #[L 0,m,yes],p]) (mkNatEq front new)
        let some q ← Mono.equal? e' (rest (times front)) | continue
        let G := .lam `n (mkConst ``Nat) (rest (times (.bvar 0))) .default
        let r := rest (times new)
        let mut p ← mkEqTrans q (← mkExpectedTypeHint (← mkCongrArg G p) (mkNatEq (rest (times front)) r))
        if let some h := start then p ← mkEqTrans h p
        return ← done r p
  return none

/-- `e < m`, also for a variable that is replaced by its definition everywhere else. -/
def underCode (e m : Expr) : M (Option Expr) := do
  if let some (t,h) := (← get).defs[e]? then
    let some lt ← under t m | return none
    return some (C ``Nat.lt_of_le_of_lt #[e,t,m,C ``Nat.le_of_eq #[e,t,h],lt])
  under e m

theorem carry_code {m s a b x : Nat} (h : s = (a+b)%m) (ha : a < m) (hb : b < m) (e : x = a ∨ x = b) :
    flag (s < x) = (a+b)/m := by
  subst h
  rcases e with rfl | rfl
  · exact carry_left ha hb
  · exact carry_right ha hb

/-- The carry of a sum as a compiler computes it, before the sum itself is rewritten. The code
equation of the sum says what the two numbers are. -/
def carry (e : Expr) : M (Option Simp.Result) := do
  if e.hasLooseBVars then return none
  let some (p,_) := flag? e | return none
  let some (s,x) := rel? p ``LT.lt | return none
  let (sum,h) ← match s with
    | .fvar v => match (← get).code.get? v with
      | some r => pure r
      | none => return none
    | _ => pure (s,← mkEqRefl s)
  let some (t,m) := bin? sum ``HMod.hMod | return none
  unless lit? m == some EVM.modulus do return none
  let some (a,b) := bin? t ``HAdd.hAdd | return none
  unless x == a || x == b do return none
  let some ha ← underCode a m | return none
  let some hb ← underCode b m | return none
  let which ← if x == a then mkAppOptM ``Or.inl #[mkNatEq x a,mkNatEq x b,← mkEqRefl x]
    else mkAppOptM ``Or.inr #[mkNatEq x a,mkNatEq x b,← mkEqRefl x]
  let r := mkNatDiv t m
  done r (← mkExpectedTypeHint (C ``carry_code #[m,s,a,b,x,h,ha,hb,which]) (mkNatEq e r))

/-- `S = A+B` for a number in limbs. For `S = c*R/m` and `B = c*(R/m)` it is `A = c*(R%m)/m`, and for
`S = (C+R)/m` and `B = R/m` it is `A = (C + R%m)/m`. -/
def highRest? (S B m : Expr) : M (Option (Expr × Expr)) := do
  let some (N,k) := bin? S ``HDiv.hDiv | return none
  unless k == m && (lit? m).any (0 < ·) do return none
  if let some (R,k) := bin? B ``HDiv.hDiv then
    if k == m then
      if let some C' ← Mono.minus? N R then
        if let some h ← Mono.equal? N (mkNatAdd C' R) then
          return some (mkNatDiv (mkNatAdd C' (mkNatMod R m)) m,C ``sum_high #[m,N,R,C',C ``lit_lt #[L 0,m,yes],h])
  let (p,as) ← (Mono.reify B).run (← get).atoms
  modify ({· with atoms := as})
  let p := p.norm
  for i in [0:as.size] do
    let some (R,k) := bin? as[i]! ``HDiv.hDiv | continue
    unless k == m && !p.isEmpty && p.all (·.2.contains i) do continue
    let c := Mono.build as (p.map fun (k,l) => (k,l.erase i))
    let some hN ← Mono.equal? N (mkNatMul c R) | continue
    let some hB ← Mono.equal? B (mkNatMul c as[i]!) | continue
    return some (mkNatDiv (mkNatMul c (mkNatMod R m)) m,C ``product_high #[m,N,B,c,R,C ``lit_lt #[L 0,m,yes],hN,hB])
  return none

/-- `R` with `X = m*B + R` where `B` has quotients by `m`: each quotient `Y/m` stands for a part `Y`
of `X`, and its remainder is a part of `R`. For a quotient `Y` by an unknown number `Y/m` has its other form. -/
def upperParts (X B m : Expr) : M (Option (Expr × Expr)) := do
  let (b,as) ← (Mono.reify B).run #[]
  let within ← Mono.atomsOf X
  let quotients ← as.mapM fun q => do
    if let some (Y,k) := bin? q ``HDiv.hDiv then if k == m then return some (Y,← mkEqRefl q)
    for Y in within do if let some h ← quotientPart? q Y m then return some (Y,h)
    return none
  let quotient (i : Nat) : Option Expr := quotients[i]!.map (·.1)
  let mut whole : Array Expr := #[]
  let mut rest : Array Expr := #[]
  let mut swaps : Array (Expr × Expr × Expr) := #[]
  for (c,l) in b.norm do
    let qs := l.filter fun i => (quotient i).isSome
    match qs with
    | [] => whole := whole.push (mkNatMul m (Mono.build as [(c,l)]))
    | [i] =>
      let some Y := quotient i | return none
      let w := Mono.build as [(c,l.erase i)]
      whole := whole.push (mkNatMul w Y)
      rest := rest.push (mkNatMul w (mkNatMod Y m))
      unless swaps.any (·.1 == Y) do
        let parts (q : Expr) := mkNatAdd (mkNatMul m q) (mkNatMod Y m)
        let some (_,h) := quotients[i]! | return none
        let back ← mkCongrArg (.lam `n (mkConst ``Nat) (parts (.bvar 0)) .default) h
        swaps := swaps.push (Y,parts as[i]!,← mkEqSymm (← mkEqTrans (← mkExpectedTypeHint back
          (mkNatEq (parts as[i]!) (parts (mkNatDiv Y m)))) (C ``Nat.div_add_mod #[Y,m])))
    | _ => return none
  if rest.isEmpty then return none
  let some A ← Mono.minus? X (total whole) | return none
  -- `X = Σ w*Y + A`, then every `Y` by its parts.
  let some p ← Mono.equal? X (total (whole.push A)) | return none
  let F ← withLocalDeclsD (swaps.map fun _ => (`y,fun _ => pure (mkConst ``Nat))) fun ys => do
    let parts := whole.map fun t => match bin? t ``HMul.hMul with
      | some (w,Y) => match swaps.findIdx? (·.1 == Y) with
        | some i => mkNatMul w ys[i]!
        | none => t
      | none => t
    mkLambdaFVars ys (total (parts.push A))
  let mut q ← mkEqRefl F
  for (_,_,h) in swaps do q ← mkCongr q h
  let next := F.beta (swaps.map (·.2.1))
  q ← mkExpectedTypeHint q (mkNatEq (total (whole.push A)) next)
  let R := total (if lit? A == some 0 then rest else rest.push A)
  let some r ← Mono.equal? next (mkNatAdd (mkNatMul m B) R) | return none
  return some (R,← mkEqTrans p (← mkEqTrans q r))

/-- `W = e` for a sum `e` of partial products that is the upper part `W = P/m` of one product. -/
private def upperOf? (W e : Expr) : M (Option Expr) := do
  if let some h ← Mono.equal? W e then return some h
  let some (P,m) := bin? W ``HDiv.hDiv | return none
  let mut now := e
  let mut proof ← mkEqRefl e
  for _ in [0:3] do
    let some r ← recompose now | return none
    proof ← mkEqTrans proof (← r.getProof)
    now := r.expr
    if let some (P',m') := bin? now ``HDiv.hDiv then
      if m' == m then
        if let some h ← Mono.equal? P P' then
          let F := .lam `n (mkConst ``Nat) (mkNatDiv (.bvar 0) m) .default
          return some (← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq W now)) (← mkEqSymm proof))
  return none

/-- `flag (W%m < Y) + X/m` is `W/m` for the sum `W = X+Y`: the middle words of a product have been joined already, and
their carry is still a test. -/
def joinedCarry (e : Expr) : M (Option Simp.Result) := do
  let atoms ← Mono.atomsOf e
  for f in atoms do
    let some (p,_) := flag? f | continue
    let some (u,Y) := rel? p ``LT.lt | continue
    let some (W,m) := bin? u ``HMod.hMod | continue
    if (lit? m).all (· = 0) || (lit? Y).isSome || (bin? W ``HDiv.hDiv).isNone then continue
    for Z in atoms do
      let some (X,k) := bin? Z ``HDiv.hDiv | continue
      unless k == m && X != W do continue
      let front := mkNatAdd f Z
      for w in ← Mono.cofactors e f do
        let times (x : Expr) := if lit? w == some 1 then x else mkNatMul w x
        let some o ← Mono.minus? e (times front) | continue
        let some h ← upperOf? W (mkNatAdd X Y) | break
        let some small ← under Y m | break
        let new := mkNatDiv W m
        let p ← mkExpectedTypeHint (C ``carry_joined #[m,W,X,Y,small,h]) (mkNatEq front new)
        let rest (x : Expr) := if lit? o == some 0 then x else mkNatAdd x o
        let some q ← Mono.equal? e (rest (times front)) | break
        let G := .lam `n (mkConst ``Nat) (rest (times (.bvar 0))) .default
        let r := rest (times new)
        return ← done r (← mkEqTrans q (← mkExpectedTypeHint (← mkCongrArg G p) (mkNatEq (rest (times front)) r)))
  return none

/-- `flag (X/m%m < B%m) + B/m` is `X/m²`: a carry and the part above it, also with a common factor. -/
def rejoinCarry (e : Expr) : M (Option Simp.Result) := do
  let atoms ← Mono.atomsOf e
  for f in atoms do
    let some (p,_) := flag? f | continue
    let some (u,v) := rel? p ``LT.lt | continue
    let (some (S,m),some (B,k)) := (bin? u ``HMod.hMod,bin? v ``HMod.hMod) | continue
    let some (X,k') := bin? S ``HDiv.hDiv | continue
    let some N := lit? m | continue
    unless k == m && k' == m && 0 < N do continue
    let (Q,h) := quotientOf B m
    let mut e' := e
    let mut start := h
    let mut held := Q
    unless atoms.contains Q do
      let mut found := none
      if h.isNone then
        for Z in atoms do
          if found.isNone then if let some h ← quotientPart? Z B m then found := some (Z,h)
          let some (B',k) := bin? Z ``HDiv.hDiv | continue
          if k == m && found.isNone then
            if let some h ← Mono.equal? B' B then
              let F := .lam `n (mkConst ``Nat) (mkNatDiv (.bvar 0) m) .default
              found := some (Z,← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq Z Q))
      let some (Z,h) := found | continue
      held := Z
      start := some h
    if let some h := start then
      let F := .lam `n (mkConst ``Nat) (Mono.swap held (.bvar 0) e) .default
      e' := Mono.swap held (mkNatDiv B m) e
      start := some (← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq e e'))
    let front := mkNatAdd f (mkNatDiv B m)
    for w in ← Mono.cofactors e' f do
      let times (x : Expr) := if lit? w == some 1 then x else mkNatMul w x
      let some o ← Mono.minus? e' (times front) | continue
      let some (R,h) ← upperParts X B m | break
      let K := L (N*N)
      let some small ← under R K | break
      let new := mkNatDiv X K
      let p ← mkExpectedTypeHint (C ``carry_next #[m,K,X,B,R,C ``lit_lt #[L 0,m,yes],yes,h,small]) (mkNatEq front new)
      let rest (x : Expr) := if lit? o == some 0 then x else mkNatAdd x o
      let some q ← Mono.equal? e' (rest (times front)) | break
      let G := .lam `n (mkConst ``Nat) (rest (times (.bvar 0))) .default
      let r := rest (times new)
      let mut p ← mkEqTrans q (← mkExpectedTypeHint (← mkCongrArg G p) (mkNatEq (rest (times front)) r))
      if let some h := start then p ← mkEqTrans h p
      return ← done r p
  return none

/-- `a+b ≤ 1` if one of them is the carry out of the middle words of a sum `A`, and the other one appears
when the carry of the lowest words is added. The numbers may be long, so no general comparison is asked. -/
def oneCarry? (a b : Expr) : M (Option Expr) := do
  for (f,c,rule) in [(a,b,``carry_once),(b,a,``carry_once')] do
    let some (p,_) := flag? f | continue
    let some (u,v) := rel? p ``LT.lt | continue
    let (some (S,m),some (B,k)) := (bin? u ``HMod.hMod,bin? v ``HMod.hMod) | continue
    let (some (X,k'),some (A,k'')) := (bin? S ``HDiv.hDiv,bin? c ``HDiv.hDiv) | continue
    let some N := lit? m | continue
    unless k == m && k' == m && k'' == m && 0 < N do continue
    let some (n,two) ← hi A | continue
    unless n+2 ≤ 2*N do continue
    let some same ← sameLow.congruent? m A B | continue
    let some (R,h) ← upperParts X B m | continue
    let some small ← under R (L (2*N)) | continue
    let two := C ``le_of_ends #[mkNatAdd A (L 2),mkNatMul (L 2) m,L (n+2),L (2*N),
      C ``Nat.add_le_add_right #[A,L n,two,L 2],C ``Nat.le_of_ble_eq_true #[L (2*N),mkNatMul (L 2) m,yes],yes]
    return some (C rule #[m,X,B,R,A,C ``lit_lt #[L 0,m,yes],h,small,two,same])
  return none

/-- The carry `flag (S%m < B)` of a sum in normal form: `B` is a part of the polynomial `S`. -/
def carryOf (e u v : Expr) : M (Option Simp.Result) := do
  let some (S,m) := bin? u ``HMod.hMod | return none
  let some N := lit? m | return none
  if N = 0 || (lit? v).isSome then return none
  let part := match bin? v ``HMod.hMod with
    | some (B,k) => if k == m then some B else none
    | none => none
  if let some (X,k) := bin? S ``HDiv.hDiv then
    if k == m && part.isNone then
      if let some (R,h) ← upperParts X v m then
        let K := L (N*N)
        let some small ← under R K | return none
        let some lt ← under v m | return none
        let r := mkNatDiv X K
        return ← done r (← mkExpectedTypeHint (C ``carry_last #[m,K,X,v,R,C ``lit_lt #[L 0,m,yes],yes,h,small,lt]) (mkNatEq e r))
  let some A ← Mono.minus? S (part.getD v) | do
    -- The sum is the high part of a longer number: the carry between the upper two of its three words.
    let some B := part | return none
    let some (A,h) ← highRest? S B m | return none
    let r := mkNatDiv (mkNatAdd (mkNatMod A m) v) m
    return ← done r (← mkExpectedTypeHint (C ``carry_low #[m,S,A,B,C ``lit_lt #[L 0,m,yes],h]) (mkNatEq e r))
  if (lit? A) == some 0 then return none
  let r := mkNatDiv (mkNatAdd (mkNatMod A m) v) m
  match part with
  | some B =>
    let some h ← Mono.equal? S (mkNatAdd A B) | return none
    done r (← mkExpectedTypeHint (C ``carry_low #[m,S,A,B,C ``lit_lt #[L 0,m,yes],h]) (mkNatEq e r))
  | none =>
    let some lt ← under v m | return none
    let some h ← Mono.equal? S (mkNatAdd A v) | return none
    done r (← mkExpectedTypeHint (C ``carry_word #[m,S,A,v,lt,h]) (mkNatEq e r))

section
variable {a b : Nat} {s r : Prop}
theorem parts_1 (h : s = (a = b)) : (a < b ∨ (s ∧ r)) = (a < b ∨ (a = b ∧ r)) := by rw [h]
theorem parts_2 (h : s = (a = b)) : (a < b ∨ (r ∧ s)) = (a < b ∨ (a = b ∧ r)) := by rw [h,and_comm]
theorem parts_3 (h : s = (a = b)) : ((s ∧ r) ∨ a < b) = (a < b ∨ (a = b ∧ r)) := by rw [h,or_comm]
theorem parts_4 (h : s = (a = b)) : ((r ∧ s) ∨ a < b) = (a < b ∨ (a = b ∧ r)) := by rw [h,or_comm,and_comm]
theorem parts_5 (h : s = (a = b)) : (a ≤ b ∧ (¬s ∨ r)) = (a < b ∨ (a = b ∧ r)) := by
  subst h; by_cases r <;> simp_all <;> omega
theorem parts_6 (h : s = (a = b)) : (a ≤ b ∧ (r ∨ ¬s)) = (a < b ∨ (a = b ∧ r)) := by rw [or_comm (a := r),parts_5 h]
theorem parts_7 (h : s = (a = b)) : ((¬s ∨ r) ∧ a ≤ b) = (a < b ∨ (a = b ∧ r)) := by rw [and_comm,parts_5 h]
theorem parts_8 (h : s = (a = b)) : ((r ∨ ¬s) ∧ a ≤ b) = (a < b ∨ (a = b ∧ r)) := by rw [and_comm,parts_6 h]
end

/-- A comparison part by part in the form `a < b ∨ (a = b ∧ r)`, with a proof. Code tests the parts in
any order, and its negation is `a ≤ b ∧ (a ≠ b ∨ r)`. -/
def arranged (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let same (s a b : Expr) : MetaM (Option Expr) := do
    let some (x,y) := eq? s | return none
    if x == a && y == b then return some (← mkEqRefl s)
    if x == b && y == a then return some (← mkPropExt (mkApp3 (mkConst ``eq_comm [1]) (mkConst ``Nat) x y))
    return none
  let two (op : Name) (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity op 2 then some (e.getArg! 0,e.getArg! 1) else none
  let build (rule : Name) (a b s r h : Expr) : Expr × Expr :=
    (mkOr (mkNatLT a b) (mkAnd (mkNatEq a b) r),C rule #[a,b,s,r,h])
  for (outer,inner,rel,rules) in [(``Or,``And,``LT.lt,[``parts_1,``parts_2,``parts_3,``parts_4]),
      (``And,``Or,``LE.le,[``parts_5,``parts_6,``parts_7,``parts_8])] do
    let some (p,q) := two outer e | continue
    for (first,rest,i) in [(p,q,0),(q,p,2)] do
      let some (a,b) := rel? first rel | continue
      let some (x,y) := two inner rest | continue
      for (s,r,j) in [(x,y,0),(y,x,1)] do
        let some s := if outer == ``Or then some s else s.not? | continue
        if let some h ← same s a b then return some (build rules[i+j]! a b s r h)
  return none

section
variable {m A D N K : Nat}
theorem enough_le (pos : 0 < D) (h : N = K*D) (le : m ≤ K) (l : N ≤ A) : m ≤ A/D :=
  Nat.le_trans le ((Nat.le_div_iff_mul_le pos).mpr (h ▸ l))
theorem enough_lt (pos : 0 < D) (h : N = K*D) (lt : m < K) (l : N ≤ A) : m < A/D := enough_le pos h lt l
theorem little_lt (pos : 0 < D) (h : N = K*D) (le : m ≤ K) (l : A/D < m) : A < N :=
  Nat.lt_of_not_le fun g => Nat.not_lt.mpr (enough_le pos h le g) l
theorem little_le (pos : 0 < D) (h : N = K*D) (lt : m < K) (l : A/D ≤ m) : A < N :=
  Nat.lt_of_not_le fun g => Nat.not_le.mpr (enough_lt pos h lt g) l
theorem both_left {p q : Prop} (h : p → q) : (p ∧ q) = p := propext ⟨And.left,fun x => ⟨x,h x⟩⟩
theorem both_right {p q : Prop} (h : p → q) : (q ∧ p) = p := propext ⟨And.right,fun x => ⟨h x,x⟩⟩
end

/-- `m ≤ A/D ∨ K*D ≤ A` is `m ≤ A/D` for `m ≤ K`, and `A/D < m ∧ A < K*D` is `A/D < m`. The code compares a quotient
of two words with one word: the high word is not zero, or the low one is large enough. The first case says no more
than the second. As a choice it would be learned too late for the words of a difference. -/
def quotientBound? (e : Expr) : M (Option Simp.Result) := do
  let (p,q,either) ← match e with
    | .app (.app (.const ``Or _) p) q => pure (p,q,true)
    | .app (.app (.const ``And _) p) q => pure (p,q,false)
    | _ => return none
  let quotient (x : Expr) := (bin? x ``HDiv.hDiv).isSome
  -- `N` from `N ≤ A`, or from `A < N`. A literal stands as `N-1 < A` and as `A ≤ N-1`.
  let limit (r A : Expr) : Option Expr := do
    let next (n : Expr) := (lit? n).map fun k => L (k+1)
    let part (op : Name) (turn : Bool) : Option Expr := do
      let (x,y) ← rel? r op
      let (n,B) := if turn then (y,x) else (x,y)
      guard (B == A)
      return n
    if either then part ``LE.le false <|> (part ``LT.lt false >>= next) else part ``LT.lt true <|> (part ``LE.le true >>= next)
  for (r,s,first) in [(p,q,true),(q,p,false)] do
    let some (m,B,strict) := (do
      let (x,y) ← rel? r ``LE.le
      return if either then (x,y,false) else (y,x,true)) <|> (do
      let (x,y) ← rel? r ``LT.lt
      return if either then (x,y,true) else (y,x,false)) | continue
    unless quotient B do continue
    let some (A,D) := bin? B ``HDiv.hDiv | continue
    let some N := limit s A | continue
    let K ← match lit? N, lit? D with
      | some n, some d =>
        unless d != 0 && n % d == 0 do continue
        pure (L (n/d))
      | _, _ =>
        let some (u,v) := bin? N ``HMul.hMul | continue
        if v == D then pure u else if u == D then pure v else continue
    let some h ← productIs N K D | continue
    let some pos ← proveLt (L 0) D | continue
    let some le ← (if strict then proveLt m K else proveLe m K) | continue
    let rule := match either, strict with
      | true, false => ``enough_le
      | true, true => ``enough_lt
      | false, false => ``little_lt
      | false, true => ``little_le
    -- with two cases the bound follows from the other one, otherwise the other one from the bound
    let implied ← withLocalDeclD `l (if either then s else r) fun x => do
      let (from_,to) := if either then (mkNatLE N A,r) else (r,s)
      let x' ← if either then mkExpectedTypeHint x from_ else pure x
      let pf := C rule #[m,A,D,N,K,pos,h,le,x']
      let pf := match either, rel? s ``LE.le with
        | false, some (_,k) => C ``Nat.le_of_lt_succ #[A,k,pf]
        | _, _ => pf
      mkLambdaFVars #[x] (← mkExpectedTypeHint pf to)
    let pf := match either, first with
      | true, true => C ``absorbed_right #[s,r,implied]
      | true, false => C ``absorbed_left #[s,r,implied]
      | false, true => C ``both_left #[r,s,implied]
      | false, false => C ``both_right #[r,s,implied]
    return some {expr := r, proof? := ← mkExpectedTypeHint pf (← mkEq e r)}
  return none

theorem not_right {p q : Prop} (h : ¬q) : (p ∨ q) = p := propext ⟨fun x => x.resolve_right h,Or.inl⟩
theorem not_left {p q : Prop} (h : ¬q) : (q ∨ p) = p := propext ⟨fun x => x.resolve_left h,Or.inr⟩

/-- `p ∨ K*D ≤ A` is `p` if a fact bounds the quotient `A/D` below `K`. Alone `K*D ≤ A` is not decided this way: its
negation is a fact that later steps read in this form. -/
def otherHalf? (e : Expr) : M (Option Simp.Result) := do
  let .app (.app (.const ``Or _) p) q := e | return none
  for (r,s,rule) in [(p,q,``not_right),(q,p,``not_left)] do
    let some (b,A) := rel? s ``LE.le | continue
    let some lt ← belowMultiple? A b proveLe | continue
    return some {expr := r, proof? := ← mkExpectedTypeHint (C rule #[r,s,C ``Nat.not_le_of_lt #[A,b,lt]]) (← mkEq e r)}
  return none

/-- Numbers compared part by part: the high parts, then the low parts if the high ones agree. -/
partial def byParts (e : Expr) : M (Option Simp.Result) := do
  if let some r ← otherHalf? e then return r
  if let some r ← positiveParts? e then return r
  if let some r ← quotientBound? e then return r
  if let some (e',h) ← arranged e then
    if e' != e then
      let some r ← byParts e' | return none
      return ← done r.expr (← mkEqTrans h (← r.getProof))
  let (first,rest) ← match e with
    | .app (.app (.const ``Or _) p) q => pure (some p,q)
    | .app (.app (.const ``And _) _) _ => pure (none,e)
    | _ => return none
  let .app (.app (.const ``And _) same) low := rest | return none
  if first.isNone then if let some r ← zeroParts? e then return r
  let some (a,b) := eq? same | return none
  if let some p := first then unless (rel? p ``LT.lt) == some (a,b) do return none
  let (kind,c,d) ← match first, rel? low ``LT.lt, rel? low ``LE.le, eq? low with
    | some _, some (c,d), _, _ => pure (0,c,d)
    | some _, _, some (c,d), _ => pure (1,c,d)
    | none, _, _, some (c,d) => pure (2,c,d)
    | _, _, _, _ => return none
  let (some (U,m),some (V,m')) := (bin? c ``HMod.hMod,bin? d ``HMod.hMod) | return none
  let some k := lit? m | return none
  unless m == m' && 0 < k do return none
  let pos := C ``lit_lt #[L 0,m,yes]
  let mk (u v : Expr) := match kind with
    | 0 => mkNatLT u v
    | 1 => mkNatLE u v
    | _ => mkNatEq u v
  if a == mkNatDiv U m && b == mkNatDiv V m then
    let pf := match kind with
      | 0 => C ``parts_lt #[m,U,V,pos]
      | 1 => C ``parts_le #[m,U,V,pos]
      | _ => C ``parts_eq #[m,U,V]
    return ← done (mk U V) pf
  let (some (u,n),some (v,n')) := (bin? a ``HMod.hMod,bin? b ``HMod.hMod) | do
    -- One part has lost its reduction, because it is known to be a word.
    let whole (x q n : Expr) : M (Option (Expr × Expr)) := do
      unless x == q && (lit? n).any (0 < ·) do return none
      let some lt ← under x n | return none
      return some (mkNatMod x n,← mkEqSymm (C ``Nat.mod_eq_of_lt #[x,n,lt]))
    let (a',b',ha,hb) ← match bin? a ``HMod.hMod, bin? b ``HMod.hMod with
      | some (_,n), none =>
        let some (b',h) ← whole b (mkNatDiv V m) n | return none
        pure (a,b',← mkEqRefl a,h)
      | none, some (_,n) =>
        let some (a',h) ← whole a (mkNatDiv U m) n | return none
        pure (a',b,h,← mkEqRefl b)
      | _, _ => return none
    let build (a b : Expr) : Expr :=
      let rest := mkAnd (mkNatEq a b) low
      if first.isSome then mkOr (mkNatLT a b) rest else rest
    let F ← withLocalDeclsD #[(`a,fun _ => pure (mkConst ``Nat)),(`b,fun _ => pure (mkConst ``Nat))] fun xs =>
      mkLambdaFVars xs (build xs[0]! xs[1]!)
    let e' := build a' b'
    let p ← mkExpectedTypeHint (← mkCongr (← mkCongrArg F ha) hb) (← mkEq e e')
    let some r ← byParts e' | return none
    return ← done r.expr (← mkEqTrans p (← r.getProof))
  let some N := lit? n | return none
  unless n == n' && u == mkNatDiv U m && v == mkNatDiv V m do return none
  let K := L (k*N)
  let pf := match kind with
    | 0 => C ``middle_lt #[m,n,K,U,V,pos,yes]
    | 1 => C ``middle_le #[m,n,K,U,V,pos,yes]
    | _ => C ``middle_eq #[m,n,K,U,V,yes]
  done (mk (mkNatMod U K) (mkNatMod V K)) pf

/-- The difference `e = (a+m-b)%m` of two words. -/
def wordDifference (e a b m : Expr) : M (Option Simp.Result) := do
  if let some r ← highHalf e then return r
  let some lt ← under a m | return none
  if let some r ← partDifference a b m then return r
  if let some r ← lessPart? (proveLt (L 0)) e a b m then return r
  -- The low word of a difference of longer numbers. It comes first: the rules for the other
  -- words need the whole difference, also when the low words do not borrow.
  if let some (A,k) := bin? a ``HMod.hMod then
    if k == m then
      if let some (B,k) := bin? b ``HMod.hMod then
        if k == m then
          if let some le ← proveLe B A then
            return ← done (mkNatMod (mkNatSub A B) m) (C ``low_sub #[m,A,B,C ``lit_lt #[L 0,m,yes],le])
      if let some small ← under b m then
        if let some le ← proveLe b A then
          return ← done (mkNatMod (mkNatSub A b) m) (C ``low_difference #[m,A,b,le,C ``Nat.le_of_lt #[b,m,small]])
  if let some le ← proveLe b a then
    notePositive a b
    return ← done (mkNatSub a b) (C ``word_sub #[m,a,b,le,lt])
  return none

/-- The high part of a difference in two words, `x/k - flag (x%k < y)`, also with a number added against a wrap. -/
def highDifference? (a b : Expr) : M (Option Simp.Result) := do
  let some (p,_) := flag? b | return none
  let some (u,y) := rel? p ``LT.lt | return none
  let some (x,k) := bin? u ``HMod.hMod | return none
  if (lit? k).isNone then return none
  let high := mkNatDiv x k
  let top := (bin? a ``HAdd.hAdd).bind fun (a,c) => if a == high && (lit? c).isSome then some c else none
  unless a == high || top.isSome do return none
  let some small ← under y k | return none
  let some le ← proveLe y x | return none
  let r := mkNatDiv (mkNatSub x y) k
  match top with
  | some c => done (mkNatAdd r c) (C ``sub_high_top #[k,x,y,c,small,le])
  | none => done r (C ``sub_high #[k,x,y,small,le])

theorem part_sub {a b r : Nat} (h : a = r+b) : a-b = r := by rw [h,Nat.add_sub_cancel]

theorem lt_sub_lit (k x c : Nat) : (k < x-c) = (k+c < x) := propext Nat.lt_sub_iff_add_lt

/-- The word that names `x/d`, if the term is `x/(c*d)` or `x/(d*c)`: the name, `x`, `c`, `d`, the order and the proof. -/
def highOf? (named : ExprMap (Expr × Expr)) (e : Expr) : Option (Expr × Expr × Expr × Expr × Bool × Expr) := do
  let (x,m) ← bin? e ``HDiv.hDiv
  let (a,b) ← bin? m ``HMul.hMul
  [(a,b,false),(b,a,true)].findSome? fun (c,d,flip) => (named[mkNatDiv x d]?).map fun (v,h) => (v,x,c,d,flip,h)

/-- The word that names `n/d`, if the term compares `n` with `c*d`: the name, `n`, `c`, `d`, the order of the product,
whether the product is on the left, and the proof. -/
def comparedWith? (named : ExprMap (Expr × Expr)) (e : Expr) : Option (Expr × Expr × Expr × Expr × Bool × Bool × Expr) := do
  let (m,n,left) ← (rel? e ``LE.le).map (fun (a,b) => (a,b,true)) <|> (rel? e ``LT.lt).map (fun (a,b) => (b,a,false))
  let (a,b) ← bin? m ``HMul.hMul
  [(a,b,false),(b,a,true)].findSome? fun (c,d,flip) => (named[mkNatDiv n d]?).map fun (v,h) => (v,n,c,d,flip,left,h)

/-- Whether a name takes the place of the term or of a part of it. -/
def nameable (named : ExprMap (Expr × Expr)) (e : Expr) : Bool :=
  named.contains e || (highOf? named e).isSome || (comparedWith? named e).isSome

theorem named_least {n c d v l : Nat} (h : n/d = v) (low : l ≤ d) (pos : Nat.blt 0 l = true) : (c*d ≤ n) = (c ≤ v) :=
  h ▸ propext (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le (by simpa using pos) low)).symm
theorem named_least' {n c d v l : Nat} (h : n/d = v) (low : l ≤ d) (pos : Nat.blt 0 l = true) : (d*c ≤ n) = (c ≤ v) := by
  rw [Nat.mul_comm]; exact named_least h low pos
theorem named_most {n c d v l : Nat} (h : n/d = v) (low : l ≤ d) (pos : Nat.blt 0 l = true) : (n < c*d) = (v < c) :=
  h ▸ propext (Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le (by simpa using pos) low)).symm
theorem named_most' {n c d v l : Nat} (h : n/d = v) (low : l ≤ d) (pos : Nat.blt 0 l = true) : (n < d*c) = (v < c) := by
  rw [Nat.mul_comm]; exact named_most h low pos

theorem named_high {x c d v : Nat} (h : x/d = v) : x/(c*d) = v/c := by rw [Nat.mul_comm,← Nat.div_div_eq_div_mul,h]
theorem named_high' {x c d v : Nat} (h : x/d = v) : x/(d*c) = v/c := by rw [← Nat.div_div_eq_div_mul,h]

theorem or_below {a b m k : Nat} (h : Nat.beq (2^k) m = true) : (a ||| b < m) = (a < m ∧ b < m) := by
  obtain rfl := Nat.eq_of_beq_eq_true h
  exact propext ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h,Nat.lt_of_le_of_lt Nat.right_le_or h⟩,fun ⟨x,y⟩ => Nat.or_lt_two_pow x y⟩
theorem or_most {a b l k : Nat} (h : Nat.beq (2^k) (l+1) = true) : (a ||| b ≤ l) = (a ≤ l ∧ b ≤ l) := by
  have := @or_below a b (l+1) k h
  simpa only [Nat.lt_succ_iff] using this
theorem or_least {a b m k : Nat} (h : Nat.beq (2^k) m = true) : (m ≤ a ||| b) = (m ≤ a ∨ m ≤ b) := by
  have := @or_below a b m k h
  apply propext
  rw [← Nat.not_lt,this,Decidable.not_and_iff_or_not,Nat.not_lt,Nat.not_lt]
theorem square_wrap {a b n : Nat} (h : b ≤ n) : (a+n-b)*(a+n-b)%n = ((a-b)*(a-b)+(b-a)*(b-a))%n := by
  rcases Nat.le_total b a with le | le
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have e : b+d+n-b = d+n := by omega
    rw [e,Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le le,Nat.zero_mul,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.add_assoc,
      ← Nat.mul_comm n d,← Nat.mul_add n d,Nat.add_mul_mod_self_left]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_left d a) h)
    have e : a+(d+c)-(a+d) = c := by omega
    rw [e,Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le le,Nat.zero_mul,Nat.zero_add]
    have : c*c + (d+c)*d = d*d + (d+c)*c := by rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm d c]; omega
    have l := Nat.add_mul_mod_self_left (c*c) (d+c) d
    have r := Nat.add_mul_mod_self_left (d*d) (d+c) c
    rw [← l,this,r]
theorem square_wrap_left {u a b n : Nat} (h : b ≤ n) : (u+(a+n-b)*(a+n-b))%n = (u+((a-b)*(a-b)+(b-a)*(b-a)))%n := by
  rw [Nat.add_mod,square_wrap h,← Nat.add_mod]
theorem square_wrap_right {u a b n : Nat} (h : b ≤ n) : ((a+n-b)*(a+n-b)+u)%n = (((a-b)*(a-b)+(b-a)*(b-a))+u)%n := by
  rw [Nat.add_mod,square_wrap h,← Nat.add_mod]

/-- A joined word is below a power of two if its parts are, and at least one if one of them is. -/
def joinedSize? (e : Expr) : M (Option Simp.Result) := do
  let power (n : Nat) := if n = 2^n.log2 then some (n.log2) else none
  if let some (x,y) := rel? e ``LT.lt then
    let (some (a,b),some m) := (bin? x ``HOr.hOr,lit? y) | return none
    let some k := power m | return none
    return ← done (mkAnd (mkNatLT a y) (mkNatLT b y)) (C ``or_below #[a,b,y,L k,yes])
  let some (x,y) := rel? e ``LE.le | return none
  if let (some (a,b),some l) := (bin? x ``HOr.hOr,lit? y) then
    let some k := power (l+1) | return none
    return ← done (mkAnd (mkNatLE a y) (mkNatLE b y)) (C ``or_most #[a,b,y,L k,yes])
  if let (some m,some (a,b)) := (lit? x,bin? y ``HOr.hOr) then
    let some k := power m | return none
    return ← done (mkOr (mkNatLE x a) (mkNatLE x b)) (C ``or_least #[a,b,x,L k,yes])
  return none

/-- The square of a difference that may have wrapped around, in a sum of which only the low word counts. -/
def wrappedSquare? (x m : Expr) : M (Option Simp.Result) := do
  let square? (e : Expr) : Option (Expr × Expr) := do
    let (u,v) ← bin? e ``HMul.hMul
    guard (u == v)
    let (s,b) ← bin? u ``HSub.hSub
    let (a,n) ← bin? s ``HAdd.hAdd
    guard (n == m)
    return (a,b)
  let both (a b : Expr) := mkNatAdd (mkNatMul (mkNatSub a b) (mkNatSub a b)) (mkNatMul (mkNatSub b a) (mkNatSub b a))
  if let some (a,b) := square? x then
    let some le ← proveLe b m | return none
    return ← done (mkNatMod (both a b) m) (C ``square_wrap #[a,b,m,le])
  let some (u,v) := bin? x ``HAdd.hAdd | return none
  if let some (a,b) := square? v then
    let some le ← proveLe b m | return none
    return ← done (mkNatMod (mkNatAdd u (both a b)) m) (C ``square_wrap_left #[u,a,b,m,le])
  if let some (a,b) := square? u then
    let some le ← proveLe b m | return none
    return ← done (mkNatMod (mkNatAdd (both a b) v) m) (C ``square_wrap_right #[v,a,b,m,le])
  return none

theorem restore {x k l m : Nat} (le : k ≤ x) (h : Nat.beq (k+m) l = true) : x-k+l = x+m := by
  have := Nat.eq_of_beq_eq_true h; omega
theorem restore_all {x k : Nat} (le : k ≤ x) : x-k+k = x := Nat.sub_add_cancel le
theorem restore_part {x k l m : Nat} (le : k ≤ x) (h : Nat.beq (l+m) k = true) : x-k+l = x-m := by
  have := Nat.eq_of_beq_eq_true h; omega

/-- A constant that was taken from a number and is added to it again. -/
def restored? (e : Expr) : M (Option Simp.Result) := do
  let some (a,l) := bin? e ``HAdd.hAdd | return none
  let some (x,k) := bin? a ``HSub.hSub | return none
  let (some K,some N) := (lit? k,lit? l) | return none
  let some le ← proveLe k x | return none
  if K = N then return ← done x (C ``restore_all #[x,k,le])
  let m := L (max K N - min K N)
  if K < N then done (mkNatAdd x m) (C ``restore #[x,k,l,m,le,yes]) else done (mkNatSub x m) (C ``restore_part #[x,k,l,m,le,yes])

/-- What stays when `u-v` leaves `u`: a pool pays the difference and keeps `v`. -/
theorem sub_sub {u v : Nat} (h : v ≤ u) : u-(u-v) = v := Nat.sub_sub_self h
def stays? (e : Expr) : M (Option Simp.Result) := do
  let some (u,d) := bin? e ``HSub.hSub | return none
  let some (u',v) := bin? d ``HSub.hSub | return none
  unless u == u' do return none
  let some le ← proveLe v u | return none
  return ← done v (C ``sub_sub #[u,v,le])

/-- Reassemble the remainder of a two-word dividend. ADDMOD takes its
low word directly, including when the sum overflows the word size. -/
theorem remainderWords (n w d : Nat) :
    (n/w*(w%d)%d + n%w)%d = n%d := by
  rw [Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_comm (n/w),Nat.div_add_mod]

private def remainderWords? (sum d : Expr) : Option (Expr × Expr) := do
  let (a,b) ← bin? sum ``HAdd.hAdd
  let (n,w) ← bin? b ``HMod.hMod
  let (high,m) ← bin? a ``HMod.hMod
  guard (d == m && high == mkNatMul (mkNatDiv n w) (mkNatMod w d))
  return (mkNatMod n d,C ``remainderWords #[n,w,d])

/-- One rewriting step at the root of a term whose parts are already normal. -/
def step (e : Expr) : M (Option Simp.Result) := do
  if e.hasLooseBVars then return none
  if let some (true?,h) := (← get).truths[e]? then
    return ← if true? then done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e h)
      else done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e h)
  if let some (t,h) := (← get).defs[e]? then return ← done t h
  if (← get).names || (← get).shares then
    if let some (v,h) := (← get).named[e]? then return ← done v h
    -- the high word of a named quotient: `n/(c*d)` is `n/d/c`
    if let some (v,x,c,d,flip,h) := highOf? (← get).named e then
      return ← done (mkNatDiv v c) (if flip then C ``named_high' #[x,c,d,v,h] else C ``named_high #[x,c,d,v,h])
    if let some (v,n,c,d,flip,left,h) := comparedWith? (← get).named e then
      let (l,q) ← lo d
      if 0 < l then
        let name := match left,flip with
          | true,false => ``named_least | true,true => ``named_least' | false,false => ``named_most | false,true => ``named_most'
        let args := #[n,c,d,v,L l,h,q,yes]
        return ← done (if left then mkNatLE c v else mkNatLT v c) (C name args)
  if let some r ← joinedSize? e then return some r
  if e.isAppOfArity ``Or 2 || e.isAppOfArity ``And 2 then return ← byParts e
  -- A number less a part of it. The two may be the same products in another order.
  if let some (a,b) := bin? e ``HSub.hSub then
    if let some r ← stays? e then return some r
    if (lit? a).isSome || (lit? b).isSome then return none
    if let some r ← lessHigh? proveLe e a b then return some r
    if (← get).shares then if let some r ← highDifference? a b then return some r
    if let some r ← restDifference? under quotientOf e a b then return some r
    let some r ← Mono.minus? a b | return none
    let some h ← Mono.equal? a (mkNatAdd r b) | return none
    return ← done r (C ``part_sub #[a,b,r,h])
  if (bin? e ``HAdd.hAdd).isSome then
    if let some r ← restored? e then return some r
    if let some r ← recompose e then return r
    if let some r ← rejoin e then return r
    if let some (r,pf) ← Gather.gather? highPart sameResidue? e none then return ← done r pf
    if let some r ← digits? e then return r
    if let some r ← cut? e then return r
    if let some r ← rejoinCarry e then return r
    return ← joinedCarry e
  if let some (p,_) := flag? e then
    if let some (k,x) := rel? p ``LE.le then
      if let some K := lit? k then
        if K = EVM.modulus then
          if let some lt ← under x (L (2*K)) then
            return ← done (mkNatDiv x k) (← mkExpectedTypeHint
              (← mkAppM ``carry_bit #[C ``lit_lt #[L 0,k,yes],lt]) (mkNatEq e (mkNatDiv x k)))
    if let some (k,x) := rel? p ``LT.lt then
      if (lit? k).any (· + 1 = EVM.modulus) then
        let m := L EVM.modulus
        if let some lt ← under x (L (2*EVM.modulus)) then
          let next ← mkExpectedTypeHint yes (← mkEq (mkApp2 (mkConst ``Nat.beq) (mkNatAdd k (L 1)) m) (mkConst ``Bool.true))
          return ← done (mkNatDiv x m) (← mkExpectedTypeHint
            (← mkAppM ``carry_bit' #[next,lt]) (mkNatEq e (mkNatDiv x m)))
    if let some (u,v) := rel? p ``LT.lt then return ← carryOf e u v
    return none
  if let some (x,m) := bin? e ``HMod.hMod then
    if let some (r,pf) := remainderWords? x m then return ← done r pf
    let some N := lit? m | do
      if let some p ← proveLeCheap (mkNatAdd x (L 1)) m then return ← done x (C ``Nat.mod_eq_of_lt #[x,m,p])
      if let some r ← digit? x m (rest := true) then return some r
      if let some r ← wholeShare? proveLt proveLe x m (rest := true) then return some r
      let p ← ordered x false
      let q ← orderedDivisor m
      if p.isNone && q.isNone then return none
      let (x',p) ← match p with | some r => pure r | none => pure (x,← mkEqRefl x)
      let (m',q) ← match q with | some r => pure r | none => pure (m,← mkEqRefl m)
      return ← done (mkNatMod x' m') (C ``same_mod #[x,m,x',m',p,q])
    if N = 0 then return none
    if N = 1 then return ← done (L 0) (← mkExpectedTypeHint (C ``Nat.mod_one #[x]) (mkNatEq e (L 0)))
    if let some lt ← under x m then return ← done x (C ``word_small #[m,x,lt])
    if let some r ← wrappedSquare? x m then return some r
    if let some r ← lastDigit? x m then return some r
    if let some (a,k) := bin? x ``HAdd.hAdd then
      if let some K := lit? k then
        -- A literal was subtracted.
        if 0 < K && K < N && K > N/2 then
          -- Of the low word of a number: it is the low word of the difference, also if the word itself is smaller.
          if let some (whole,n) := bin? a ``HMod.hMod then if n == m then
            let b := L (N-K)
            if let some le ← proveLe b whole then
              let r := mkNatMod (mkNatSub whole b) m
              return ← done r (← mkExpectedTypeHint (C ``less_low
                #[m,k,whole,yes,← mkExpectedTypeHint le (mkNatLE (mkNatSub m k) whole)]) (mkNatEq e r))
          if let some lt ← under a m then
            let b := L (N-K)
            if let some le ← proveLe b a then
              return ← done (mkNatSub a b) (← mkExpectedTypeHint
                (C ``word_sub_lit #[m,a,k,C ``Nat.le_of_ble_eq_true #[k,m,yes],
                  ← mkExpectedTypeHint le (mkNatLE (mkNatSub m k) a),lt]) (mkNatEq e (mkNatSub a b)))
    -- The same for a number of several words, of which this is the low one.
    if let some (u,v) := bin? x ``HAdd.hAdd then
      for (a,k,rule) in [(u,v,``low_sub_lit),(v,u,``low_sub_lit')] do
        let some K := lit? k | continue
        unless 0 < K && K < N && K > N/2 && (lit? a).isNone do continue
        let b := L (N-K)
        if let some le ← proveLe b a then
          let r := mkNatMod (mkNatSub a b) m
          return ← done r (← mkExpectedTypeHint (C rule #[m,a,k,C ``Nat.le_of_ble_eq_true #[k,m,yes],
            ← mkExpectedTypeHint le (mkNatLE (mkNatSub m k) a)]) (mkNatEq e r))
    if let some (x',pf) ← upperWord m x then
      return ← done (mkNatMod x' m) pf
    if let some (y,b) := bin? x ``HSub.hSub then
      -- A literal less a number: `a+N` has become one literal.
      if let some K := lit? y then
        if N ≤ K && K-N < N then
          let a := L (K-N)
          if let some le ← proveLe b a then
            return ← done (mkNatSub a b) (C ``word_sub_from #[m,y,a,b,yes,le,C ``lit_lt #[a,m,yes]])
      -- A cap can pay several debits. If the sum fits, discharge the wrap
      -- once for the whole sum, even when the compiler folded cap + m.
      if let some (k,u) := bin? y ``HSub.hSub then
        if let some K := lit? k then
          if N ≤ K && K-N < N then
            let a := L (K-N)
            let total := mkNatAdd u b
            if let some le ← proveLe total a then
              let F := .lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default
              let eq ← mkCongrArg F (C ``Nat.sub_sub #[k,u,b])
              let pf := C ``word_sub_from #[m,k,a,total,yes,le,C ``lit_lt #[a,m,yes]]
              return ← done (mkNatSub a total) (← mkEqTrans eq pf)
      if let some (a,w) := bin? y ``HAdd.hAdd then
        if lit? w == some N then return ← wordDifference e a b m
        if lit? a == some N then
          let e' := mkNatMod (mkNatSub (mkNatAdd w a) b) m
          let some r ← wordDifference e' w b m | return none
          let F := .lam `n (mkConst ``Nat) (mkNatMod (mkNatSub (.bvar 0) b) m) .default
          let p ← mkExpectedTypeHint (← mkCongrArg F (C ``Nat.add_comm #[a,w])) (mkNatEq e e')
          return ← done r.expr (← mkEqTrans p (← r.getProof))
        for (k,u,rule) in [(a,w,``wrap_both),(w,a,``wrap_both')] do
          let some K := lit? k | continue
          unless N/2 < K && K < N && (lit? u).isNone do continue
          let all := mkNatAdd b (L (N-K))
          if let some le ← proveLe all u then
            let r := mkNatMod (mkNatSub u all) m
            return ← done r (← mkExpectedTypeHint (C rule #[m,u,b,k,C ``Nat.le_of_ble_eq_true #[k,m,yes],
              ← mkExpectedTypeHint le (mkNatLE (mkNatAdd b (mkNatSub m k)) u)]) (mkNatEq e r))
    if let some (x',pf) ← excess? x m N then return ← done (mkNatMod x' m) pf
    -- Reduction of the parts is redundant under the outer one.
    if let some (x',pf) ← strip m x then return ← done (mkNatMod x' m) pf
    if let some (x',pf) ← Gather.gather? highPart sameResidue? x N then return ← done (mkNatMod x' m) pf
    if let some (x',pf) ← borrowless m x then return ← done (mkNatMod x' m) pf
    if let some r ← restLimbs? highPart e x m then return some r
    if let some lt ← quotientPartUnder? proveLt x m then
      noteBound x m lt
      return ← done x (C ``word_small #[m,x,lt])
    if let some lt ← proveLt x m then
      noteBound x m lt
      return ← done x (C ``word_small #[m,x,lt])
    if let some (x',p) ← ordered x true then
      return ← done (mkNatMod x' m) (C ``same_mod #[x,m,x',m,p,← mkEqRefl m])
    return none
  if let some (x,d) := bin? e ``HDiv.hDiv then
    if let some D := lit? d then
      if 0 < D then
        if let some lt ← under x d then return ← done (L 0) (C ``Nat.div_eq_of_lt #[x,d,lt])
        -- A power of two by a power of two.
        if let some (b,n) := bin? x ``HPow.hPow then
          if lit? b == some 2 && (lit? n).isNone then
            if let some k := two D then
              if let some le ← proveLe (L k) n then
                let r ← mkAppM ``HPow.hPow #[L 2,mkNatSub n (L k)]
                return ← done r (← mkExpectedTypeHint (C ``two_div #[n,L k,le]) (mkNatEq e r))
        if 1 < D then if let some (r,pf) ← multiples? x D then return ← done r pf
    if (lit? d).isNone then
      if let some p ← proveLeCheap (mkNatAdd x (L 1)) d then return ← done (L 0) (C ``Nat.div_eq_of_lt #[x,d,p])
    if let some r ← digit? x d then return some r
    if let some r ← wholeShare? proveLt proveLe x d then return some r
    if (lit? d).isNone then
      if let some lt ← belowDivisor x d then return ← done (L 0) (C ``Nat.div_eq_of_lt #[x,d,lt])
      if let some lt ← belowMultiple? x d proveLe then return ← done (L 0) (C ``Nat.div_eq_of_lt #[x,d,lt])
    let p ← ordered x (lit? d).isSome
    let q ← orderedDivisor d
    if p.isNone && q.isNone then
      if (lit? d).isNone && !(← get).inside then recordShare x d
      return none
    let (x',p) ← match p with | some r => pure r | none => pure (x,← mkEqRefl x)
    let (d',q) ← match q with | some r => pure r | none => pure (d,← mkEqRefl d)
    return ← done (mkNatDiv x' d') (C ``same_div #[x,d,x',d',p,q])
  if let some (a,b) := bin? e ``HAnd.hAnd then
    if (lit? a).isSome && (lit? b).isNone then
      return ← done (← mkAppM ``HAnd.hAnd #[b,a]) (C ``Nat.and_comm #[a,b])
    if let some n := lit? b then
      if let some k := mask? n then
        let p := L (2^k)
        return ← done (mkNatMod a p) (← mkExpectedTypeHint
          (C ``word_mask #[a,b,L k,← mkEqRefl b]) (mkNatEq e (mkNatMod a p)))
      if let some (s,w) := hole? n then
        if let some lt ← under a (L (2^256)) then
          -- At the lowest bits nothing is left below the hole: `a % 1` would be one more term that no rule removes.
          if s = 0 then
            let r := mkNatMul (mkNatDiv a (L (2^w))) (L (2^w))
            return ← done r (← mkExpectedTypeHint
              (C ``and_hole_low #[a,L 256,L w,lt,C ``Nat.le_of_ble_eq_true #[L w,L 256,yes]]) (mkNatEq e r))
          let r := mkNatAdd (mkNatMod a (L (2^s)))
            (mkNatMul (mkNatDiv a (L (2^(s+w)))) (L (2^(s+w))))
          return ← done r (← mkExpectedTypeHint
            (C ``and_hole #[a,L 256,L s,L w,lt,C ``Nat.le_of_ble_eq_true #[L (s+w),L 256,yes]]) (mkNatEq e r))
    return none
  if let some (a,b) := bin? e ``HOr.hOr then
    if (flag? a).isNone || (flag? b).isNone then
      let bit (x : Expr) : M Bool := return (← hi x).any (·.1 ≤ 1)
      if (← bit a) && (← bit b) then
        if let some h ← (← oneCarry? a b).elim (proveLe (mkNatAdd a b) (L 1)) (pure ∘ some) then
          return ← done (mkNatAdd a b) (C ``bit_or #[a,b,h])
    for (x,y,flip) in [(a,b,false),(b,a,true)] do
      -- `D%m/p ||| D/m*2^s`, or the low word of the second part.
      let some (l,p) := bin? x ``HDiv.hDiv | continue
      let some (D,m) := bin? l ``HMod.hMod | continue
      let (some P,some M) := (lit? p,lit? m) | continue
      let (z,low) := match bin? y ``HMod.hMod with
        | some (z,k) => if k == m then (z,true) else (y,false)
        | none => (y,false)
      let some (h,q) := bin? z ``HMul.hMul | continue
      let left := (lit? h).isSome
      let (h,q) := if left then (q,h) else (h,q)
      let some s := (lit? q).bind two | continue
      let (Q,same) := quotientOf D m
      unless h == Q && 0 < P && P*2^s = M do continue
      let r := if low then mkNatMod (mkNatDiv D p) m else mkNatDiv D p
      let pf := C (match low, left with
        | true, true => ``funnel_low' | true, false => ``funnel_low
        | false, true => ``funnel' | false, false => ``funnel) #[m,p,L s,D,C ``lit_lt #[L 0,p,yes],yes]
      let mk (h : Expr) : MetaM Expr := do
        let z := if left then mkNatMul q h else mkNatMul h q
        mkAppM ``HOr.hOr #[x,if low then mkNatMod z m else z]
      let mut pf ← mkExpectedTypeHint pf (mkNatEq (← mk (mkNatDiv D m)) r)
      if let some h := same then
        let F ← withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (← mk n)
        pf ← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg F h) (mkNatEq (← mk Q) (← mk (mkNatDiv D m)))) pf
      if flip then pf ← mkEqTrans (C ``Nat.or_comm #[a,b]) pf
      return ← done r (← mkExpectedTypeHint pf (mkNatEq e r))
    for (n,gone,x,y) in [(``or_field,``or_nothing,a,b),(``or_field',``or_nothing',b,a)] do
      if let some (z,k) := bin? y ``HMul.hMul then
        if let some s := (lit? k).bind two then
          let some (Y,q) ← hi y | continue
          if Y < 2^s then
            return ← done x (← mkExpectedTypeHint (C gone #[x,z,L s,C ``lt_of_hi #[L (2^s),y,L Y,q,yes]]) (mkNatEq e x))
          let t := Y.log2+1
          let free := mkNatEq (mkNatMod (mkNatDiv x k) (L (2^(t-s)))) (L 0)
          if let some h ← omega? (← get).facts.toList free then
            let r := mkNatAdd x y
            return ← done r (← mkExpectedTypeHint
              (C n #[x,z,L s,L t,yes,h,C ``lt_of_hi #[L (2^t),y,L Y,q,yes]]) (mkNatEq e r))
    for (n,x,y) in [(``or_above,a,b),(``or_above',b,a)] do
      -- `x ||| (z*2^s + w*2^t)` with `x` below `2^s` and `s ≤ t`. A field with a known value is a number
      if (bin? y ``HAdd.hAdd).isSome || (lit? y).isSome then
        if let some s := lowest y then
          if let some lt ← under x (L (2^s)) then
            let r := mkNatAdd x y
            return ← done r (← mkExpectedTypeHint (C n #[x,y,L s,lt,above s y]) (mkNatEq e r))
    for (x,y,flip) in [(a,b,false),(b,a,true)] do
      -- `x ||| 2^s*z%2^k` with `x < 2^s`: the parts have no bit in common
      let some (p,m) := bin? y ``HMod.hMod | continue
      let some k := (lit? m).bind two | continue
      let some (u,v) := bin? p ``HMul.hMul | continue
      let (z,q,n) := if (lit? u).isSome then (v,u,``or_shifted) else (u,v,``or_shifted')
      let some s := (lit? q).bind two | continue
      unless s ≤ k do continue
      let some lt ← under x (L (2^s)) | continue
      let r := mkNatAdd x y
      let pf := C n #[x,z,L s,L k,C ``Nat.le_of_ble_eq_true #[L s,L k,yes],lt]
      let pf ← if flip then mkEqTrans (C ``Nat.or_comm #[a,b]) (← mkExpectedTypeHint pf (mkNatEq (← mkAppM ``HOr.hOr #[x,y]) r)) else pure pf
      return ← done r (← mkExpectedTypeHint pf (mkNatEq e r))
    return none
  if let .app (.app (.app (.app (.app (.const ``ite _) t) c) d) a) b := e then
    if t.isConstOf ``Nat then
      -- MOD in machine form.
      if let some (x,z) := eq? c then
        if lit? z == some 0 then
          let (l,p) ← lo x
          if 0 < l then
            let pos := C ``pos_of_lo #[x,L l,p,yes]
            return ← done b (mkAppN (mkConst ``ite_eq_right [1]) #[c,d,C ``Nat.ne_of_gt #[x,L 0,pos],t,a,b])
    return none
  if let some (a,b) := rel? e ``LT.lt then
    -- `k < x-c` is a bound of `x`, which the table reads and the difference does not show.
    if let (some k,some (x,c)) := (lit? a,bin? b ``HSub.hSub) then
      if let some n := lit? c then
        if (lit? x).isNone then
          let r ← mkAppM ``LT.lt #[L (k+n),x]
          return ← done r (← mkExpectedTypeHint (C ``lt_sub_lit #[a,x,c]) (← mkEq e r))
    if let some (p,d) := flag? b then
      return ← done (mkAnd (mkNatEq a (L 0)) p) (← mkExpectedTypeHint (mkAppN (mkConst ``lt_flag) #[a,p,d])
        (← mkEq e (mkAnd (mkNatEq a (L 0)) p)))
    if let some p ← proveLeCheap (mkNatAdd a (L 1)) b then
      return ← done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e p)
    if let some p ← proveLeCheap b a then
      return ← done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e (C ``Nat.not_lt_of_le #[b,a,p]))
    -- A positive difference is a comparison, which may follow from products.
    if lit? a == some 0 then
      if let some (x,y) := bin? b ``HSub.hSub then
        if let some p ← proveLt y x then
          return ← done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e (C ``Nat.sub_pos_of_lt #[y,x,p]))
    if let some (X,m) := bin? a ``HDiv.hDiv then
      if (lit? m).any (0 < ·) && (lit? b).isNone then
        if let some (R,h) ← upperParts X b m then
          return ← done (mkConst ``False) (C ``no_carry #[m,X,b,R,C ``lit_lt #[L 0,m,yes],h])
    return ← overflow a b ``test_add ``test_add'
  if let some (a,b) := rel? e ``LE.le then
    if let some p ← proveLeCheap a b then
      return ← done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e p)
    if let some p ← proveLeCheap (mkNatAdd b (L 1)) a then
      return ← done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e (C ``Nat.not_le_of_lt #[b,a,p]))
    -- `x+k` and `k+x` give the same bound of `x`
    if let (some (k,x),some n) := (bin? a ``HAdd.hAdd,lit? b) then
      if let some K := lit? k then
        if K ≤ n && (lit? x).isNone then return ← done (mkNatLE x (L (n-K))) (← mkExpectedTypeHint (C ``left_lit_le #[k,x,b,yes]) (← mkEq e (mkNatLE x (L (n-K)))))
    if let (some (k,x),some n) := (bin? b ``HAdd.hAdd,lit? a) then
      if let some K := lit? k then
        if (lit? x).isNone then return ← done (mkNatLE (L (n-K)) x) (← mkExpectedTypeHint (C ``le_left_lit #[k,x,a]) (← mkEq e (mkNatLE (L (n-K)) x)))
    return ← overflow b a ``test_add_le ``test_add_le'
  if let some (a,b) := eq? e then
    if a == b then return ← done (mkConst ``True) (← mkAppM ``eq_self #[a])
    for (x,y) in [(a,b),(b,a)] do
      if let some p ← proveLeCheap (mkNatAdd x (L 1)) y then
        let n := C ``Nat.ne_of_lt #[x,y,p]
        let n ← if x == a then pure n else mkAppM ``Ne.symm #[n]
        return ← done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e n)
    if let some r ← highEquals e a b then return some r
    -- Numbers stand on the right, where the other rules look for them.
    if (lit? a).isSome && (lit? b).isNone then
      return ← done (mkNatEq b a) (mkApp3 (mkConst ``eq_comm [1]) (mkConst ``Nat) a b |> fun p =>
        mkApp3 (mkConst ``propext) e (mkNatEq b a) p)
    if lit? b == some 0 then
      if let some (x,y) := bin? a ``HMul.hMul then
        return ← done (mkOr (mkNatEq x b) (mkNatEq y b)) (C ``product_zero #[x,y])
      -- The code checks that a sum fits in a word by its upper part, `(a+b%m)/m + b/m = 0`. As one equation it bounds nothing.
      if let some (x,y) := bin? a ``HAdd.hAdd then
        if upper x && upper y then return ← done (mkAnd (mkNatEq x b) (mkNatEq y b)) (C ``sum_zero #[x,y])
    -- The low word of a difference is zero.
    if lit? b == some 0 then
      if let some (d,m) := bin? a ``HMod.hMod then
        if let some (x,y) := bin? d ``HSub.hSub then
          if let some le ← proveLe y x then
            return ← done (mkNatEq (mkNatMod x m) (mkNatMod y m)) (C ``difference_zero #[m,x,y,le])
    -- `x/n = 0` and the overflow test of a product.
    if lit? b == some 0 then
      if let some (x,d) := bin? a ``HDiv.hDiv then
        if let some D := lit? d then
          if 0 < D then
            return ← done (mkNatLT x d) (C ``div_eq_zero #[d,x,C ``lit_lt #[L 0,d,yes]])
        else
          let (l,p) ← lo d
          if 0 < l then return ← done (mkNatLT x d) (C ``div_eq_zero #[d,x,C ``pos_of_lo #[d,L l,p,yes]])
          if let some p ← proveLe (L 1) d then return ← done (mkNatLT x d) (C ``div_eq_zero #[d,x,p])
    for (q,o,turned) in [(a,b,false),(b,a,true)] do
      let some (x,d) := bin? q ``HDiv.hDiv | continue
      let some (z,m) := bin? x ``HMod.hMod | continue
      let some (u,v) := bin? z ``HMul.hMul | continue
      if (lit? m).isNone then continue
      for (n,f,g) in [(``test_mul,u,v),(``test_mul',v,u)] do
        if d == g && o == f then
          if let some lt ← under f m then
            let pf := C n #[m,u,v,lt]
            let some (_,_,r) := (← inferType pf).eq? | return none
            return ← done r (← if turned then mkEqTrans (mkApp3 (mkConst ``propext) e (mkNatEq b a)
              (mkApp3 (mkConst ``eq_comm [1]) (mkConst ``Nat) a b)) pf else pure pf)
    return none
  return none
where
  /-- Only bounds and table look-ups: comparisons occur in every fact. -/
  proveLeCheap (a b : Expr) : M (Option Expr) := do
    if let some p ← quickLe a b 1 then return some p
    if let some p ← partsLe a b then return some p
    -- the remainder of a product whose factors stand in another order
    let some (x,m) := bin? a ``HMod.hMod | return none
    let some h ← Mono.equal? x b | return none
    return some (C ``rest_same #[x,m,b,h])
  overflow (s x : Expr) (n n' : Name) : M (Option Simp.Result) := do
    let some (y,m) := bin? s ``HMod.hMod | return none
    if (lit? m).isNone then return none
    if let some (a,b) := bin? y ``HAdd.hAdd then
      unless x == a || x == b do return none
      let (some p,some q) := (← under a m,← under b m) | return none
      let pf := C (if x == a then n else n') #[m,a,b,p,q]
      let some (_,_,r) := (← inferType pf).eq? | return none
      return ← done r pf
    return none

end Hence.Core.Tactic
