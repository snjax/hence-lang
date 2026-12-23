import Hence.Core.Tactic.Canonical
import Hence.Core.Tactic.Rules

/-! Normal form of facts and goals, and the table of facts. -/
namespace Hence.Core.Tactic
open Lean Meta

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

def mkNatLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) Nat.mkType Nat.mkInstLT a b
def mkNatMod (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HMod.hMod [0,0,0]) Nat.mkType Nat.mkType Nat.mkType Nat.mkInstHMod a b
def mkNatDiv (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HDiv.hDiv [0,0,0]) Nat.mkType Nat.mkType Nat.mkType Nat.mkInstHDiv a b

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

private def flag? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.const ``EVM.flag _) p) d => some (p,d)
  | _ => none

def modulusPred (k : Expr) : Bool :=
  match bin? k ``HSub.hSub with
  | some (a,b) => lit? a == some EVM.modulus && lit? b == some 1
  | none => false

/-- The high half of a product as computed with MULMOD. -/
def high? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (x,m) := bin? e ``HMod.hMod | return none
  unless lit? m == some EVM.modulus do return none
  let some (x,f) := bin? x ``HSub.hSub | return none
  let some (x,_) := bin? x ``HAdd.hAdd | return none
  let some (p,_) := flag? f | return none
  let some (mm,lo) := rel? p ``LT.lt | return none
  let some (n,k) := bin? mm ``HMod.hMod | return none
  unless lit? k == some (EVM.modulus-1) || modulusPred k do return none
  let some (n',k') := bin? lo ``HMod.hMod | return none
  unless lit? k' == some EVM.modulus && n == n' do return none
  let some (a,b) := bin? n ``HMul.hMul | return none
  let some (y,_) := bin? x ``HMod.hMod | return none
  let some (y,l) := bin? y ``HSub.hSub | return none
  let some (y,_) := bin? y ``HAdd.hAdd | return none
  unless l == lo && y == mm do return none
  return some (a,b)

def under (e m : Expr) : M (Option Expr) := do
  let some M := lit? m | return none
  let some (A,p) ← hi e | return none
  return if A < M then some (C ``lt_of_hi #[m,e,L A,p,yes]) else none

/-- The high word of a product, once both factors are words. -/
def highHalf (e : Expr) : M (Option Simp.Result) := do
  let some (a,b) ← high? e | return none
  let some p ← under a (L EVM.modulus) | return none
  let some q ← under b (L EVM.modulus) | return none
  let r := mkNatDiv (mkNatMul a b) (L EVM.modulus)
  return some {expr := r, proof? := ← mkExpectedTypeHint (C ``word_high #[a,b,p,q]) (mkNatEq e r)}

/-- `x%m = x'%m` where `x'` has no reduction modulo `m` in its sums and products. -/
partial def strip (m x : Expr) : MetaM (Option (Expr × Expr)) := do
  let refl (x : Expr) := mkEqRefl (mkNatMod x m)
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

/-- The high part of a difference of two numbers held in limbs, `a - flag borrow`. -/
def highDifference (a b m : Expr) : M (Option Simp.Result) := do
  let some (p,_) := flag? b | return none
  let some (u,v) := rel? p ``LT.lt | return none
  let some (A,k) := bin? u ``HMod.hMod | return none
  unless k == m do return none
  let high := mkNatDiv A m
  if a == high then
    let some small ← under v m | return none
    let some lt ← under high m | return none
    let some le ← proveLe v A | return none
    return ← done (mkNatDiv (mkNatSub A v) m) (C ``high_sub_small #[m,A,v,le,small,lt])
  let some (B,k) := bin? v ``HMod.hMod | return none
  unless k == m && a == mkNatSub high (mkNatDiv B m) do return none
  let some lt ← under high m | return none
  let some le ← proveLe B A | return none
  return ← done (mkNatDiv (mkNatSub A B) m) (C ``high_sub_word #[m,A,B,le,lt])

private partial def summands (e : Expr) : Array Expr :=
  match bin? e ``HAdd.hAdd with
  | some (a,b) => summands a ++ summands b
  | none => #[e]
private def total (es : Array Expr) : Expr :=
  match es.toList with
  | [] => L 0
  | e :: r => r.foldl mkNatAdd e

/-- `(… + A%m*w)/m + A/m*w` is `(… + A*w)/m`: the parts of a number meet again. -/
def recompose (e : Expr) : M (Option Simp.Result) := do
  let S := summands e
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
    if let some j := S.findIdx? fun t => t == mkNatMul m q || t == mkNatMul q m then
      let r := total (#[V] ++ (S.zipIdx.filter fun (_,k) => k != i && k != j).map (·.1))
      if let some p ← omega? [] (mkNatEq e r) then return ← done r p
  for i in [0:S.size] do
    let some (T,m) := bin? S[i]! ``HDiv.hDiv | continue
    let some M := lit? m | continue
    if M = 0 then continue
    let rest := S.eraseIdxIfInBounds i
    for P in ← Mono.atomsOf T do
      let some (A,k) := bin? P ``HMod.hMod | continue
      unless k == m do continue
      let Q := mkNatDiv A m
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
      let new := mkNatDiv (Mono.swap P A T) m
      let p := C ``join #[m,T,r,A,F,C ``lit_lt #[L 0,m,yes],p]
      let p ← mkExpectedTypeHint p (mkNatEq front new)
      if others.isEmpty then
        let some q ← Mono.equal? e front | continue
        return ← done new (← mkEqTrans q p)
      let o := total others
      let some q ← Mono.equal? e (mkNatAdd front o) | continue
      let add := .lam `n (mkConst ``Nat) (mkNatAdd (.bvar 0) o) .default
      return ← done (mkNatAdd new o) (← mkEqTrans q (← mkExpectedTypeHint (← mkCongrArg add p)
        (mkNatEq (mkNatAdd front o) (mkNatAdd new o))))
  return none

/-- The carry of a sum as a compiler computes it, before the sum itself is rewritten. -/
def carry (e : Expr) : M (Option Simp.Result) := do
  if e.hasLooseBVars then return none
  let some (p,_) := flag? e | return none
  let some (s,x) := rel? p ``LT.lt | return none
  let some (t,m) := bin? s ``HMod.hMod | return none
  unless lit? m == some EVM.modulus do return none
  let some (a,b) := bin? t ``HAdd.hAdd | return none
  unless x == a || x == b do return none
  let some ha ← under a m | return none
  let some hb ← under b m | return none
  let r := mkNatDiv t m
  done r (← mkExpectedTypeHint (C (if x == a then ``carry_left else ``carry_right) #[m,a,b,ha,hb]) (mkNatEq e r))

/-- The carry `flag (S%m < B)` of a sum in normal form: `B` is a part of the polynomial `S`. -/
def carryOf (e u v : Expr) : M (Option Simp.Result) := do
  let some (S,m) := bin? u ``HMod.hMod | return none
  let some N := lit? m | return none
  if N = 0 || (lit? v).isSome then return none
  let part := match bin? v ``HMod.hMod with
    | some (B,k) => if k == m then some B else none
    | none => none
  let some A ← Mono.minus? S (part.getD v) | return none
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

/-- One rewriting step at the root of a term whose parts are already normal. -/
def step (e : Expr) : M (Option Simp.Result) := do
  if e.hasLooseBVars then return none
  if let some (true?,h) := (← get).truths[e]? then
    return ← if true? then done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e h)
      else done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e h)
  if let some (t,h) := (← get).defs[e]? then return ← done t h
  if (bin? e ``HAdd.hAdd).isSome then return ← recompose e
  if let some (p,_) := flag? e then
    if let some (k,x) := rel? p ``LE.le then
      if let some K := lit? k then
        if K = EVM.modulus then
          if let some lt ← under x (L (2*K)) then
            return ← done (mkNatDiv x k) (← mkExpectedTypeHint
              (← mkAppM ``carry_bit #[C ``lit_lt #[L 0,k,yes],lt]) (mkNatEq e (mkNatDiv x k)))
    if let some (u,v) := rel? p ``LT.lt then return ← carryOf e u v
    return none
  if let some (x,m) := bin? e ``HMod.hMod then
    let some N := lit? m | do
      let p ← ordered x false
      let q ← ordered m false
      if p.isNone && q.isNone then return none
      let (x',p) ← match p with | some r => pure r | none => pure (x,← mkEqRefl x)
      let (m',q) ← match q with | some r => pure r | none => pure (m,← mkEqRefl m)
      return ← done (mkNatMod x' m') (C ``same_mod #[x,m,x',m',p,q])
    if N = 0 then return none
    if let some lt ← under x m then return ← done x (C ``word_small #[m,x,lt])
    if let some (a,k) := bin? x ``HAdd.hAdd then
      if let some K := lit? k then
        -- A literal was subtracted.
        if 0 < K && K < N && K > N/2 then
          if let some lt ← under a m then
            let b := L (N-K)
            if let some le ← proveLe b a then
              return ← done (mkNatSub a b) (← mkExpectedTypeHint
                (C ``word_sub_lit #[m,a,k,C ``Nat.le_of_ble_eq_true #[k,m,yes],
                  ← mkExpectedTypeHint le (mkNatLE (mkNatSub m k) a),lt]) (mkNatEq e (mkNatSub a b)))
    if let some (y,b) := bin? x ``HSub.hSub then
      if let some (a,w) := bin? y ``HAdd.hAdd then
        if lit? w == some N then
          if let some r ← highHalf e then return r
          let some lt ← under a m | return none
          if let some r ← highDifference a b m then return r
          if let some le ← proveLe b a then
            return ← done (mkNatSub a b) (C ``word_sub #[m,a,b,le,lt])
          -- The low word of a difference of longer numbers.
          if let some (A,k) := bin? a ``HMod.hMod then
            if k == m then
              if let some (B,k) := bin? b ``HMod.hMod then
                if k == m then
                  if let some le ← proveLe B A then
                    return ← done (mkNatMod (mkNatSub A B) m) (C ``low_sub #[m,A,B,C ``lit_lt #[L 0,m,yes],le])
              if let some small ← under b m then
                if let some le ← proveLe b A then
                  return ← done (mkNatMod (mkNatSub A b) m) (C ``low_difference #[m,A,b,le,C ``Nat.le_of_lt #[b,m,small]])
          return none
    -- Reduction of the parts is redundant under the outer one.
    if let some (x',pf) ← strip m x then return ← done (mkNatMod x' m) pf
    if let some lt ← proveLt x m then return ← done x (C ``word_small #[m,x,lt])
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
    let p ← ordered x (lit? d).isSome
    let q ← ordered d false
    if p.isNone && q.isNone then return none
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
          let r := mkNatAdd (mkNatMod a (L (2^s)))
            (mkNatMul (mkNatDiv a (L (2^(s+w)))) (L (2^(s+w))))
          return ← done r (← mkExpectedTypeHint
            (C ``and_hole #[a,L 256,L s,L w,lt,C ``Nat.le_of_ble_eq_true #[L (s+w),L 256,yes]]) (mkNatEq e r))
    return none
  if let some (a,b) := bin? e ``HOr.hOr then
    if (flag? a).isNone || (flag? b).isNone then
      let bit (x : Expr) : M Bool := return (← hi x).any (·.1 ≤ 1)
      if (← bit a) && (← bit b) then
        if let some h ← proveLe (mkNatAdd a b) (L 1) then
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
      unless h == mkNatDiv D m && 0 < P && P*2^s = M do continue
      let r := if low then mkNatMod (mkNatDiv D p) m else mkNatDiv D p
      let pf := C (match low, left with
        | true, true => ``funnel_low' | true, false => ``funnel_low
        | false, true => ``funnel' | false, false => ``funnel) #[m,p,L s,D,C ``lit_lt #[L 0,p,yes],yes]
      let pf ← if flip then mkEqTrans (C ``Nat.or_comm #[a,b]) (← mkExpectedTypeHint pf (mkNatEq (← mkAppM ``HOr.hOr #[b,a]) r))
        else pure pf
      return ← done r (← mkExpectedTypeHint pf (mkNatEq e r))
    for (n,x,y) in [(``or_field,a,b),(``or_field',b,a)] do
      if let some (z,k) := bin? y ``HMul.hMul then
        if let some s := (lit? k).bind two then
          let some (Y,q) ← hi y | continue
          let t := Y.log2+1
          let free := mkNatEq (mkNatMod (mkNatDiv x k) (L (2^(t-s)))) (L 0)
          if let some h ← omega? (← get).facts.toList free then
            let r := mkNatAdd x y
            return ← done r (← mkExpectedTypeHint
              (C n #[x,z,L s,L t,yes,h,C ``lt_of_hi #[L (2^t),y,L Y,q,yes]]) (mkNatEq e r))
    return none
  if let .app (.app (.app (.app (.app (.const ``ite _) t) c) d) a) b := e then
    if t.isConstOf ``Nat then
      -- Shifts and MOD in machine form.
      if let some (n,_) := rel? c ``LT.lt then
        if let some k := lit? n then
          if k < 256 then
            return ← done a (mkApp6 (mkConst ``ite_eq_left [1]) t c d a b (C ``lit_lt #[n,L 256,yes]))
      if let some (x,z) := eq? c then
        if lit? z == some 0 then
          let (l,p) ← lo x
          if 0 < l then
            let pos := C ``pos_of_lo #[x,L l,p,yes]
            return ← done b (← mkAppOptM ``ite_eq_right #[c,d,t,a,b,C ``Nat.ne_of_gt #[L 0,x,pos]])
    return none
  if let some (a,b) := rel? e ``LT.lt then
    if let some p ← proveLeCheap (mkNatAdd a (L 1)) b then
      return ← done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e p)
    if let some p ← proveLeCheap b a then
      return ← done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e (C ``Nat.not_lt_of_le #[b,a,p]))
    return ← overflow a b ``test_add ``test_add'
  if let some (a,b) := rel? e ``LE.le then
    if let some p ← proveLeCheap a b then
      return ← done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e p)
    if let some p ← proveLeCheap (mkNatAdd b (L 1)) a then
      return ← done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e (C ``Nat.not_le_of_lt #[b,a,p]))
    return ← overflow b a ``test_add_le ``test_add_le'
  if let some (a,b) := eq? e then
    if a == b then return ← done (mkConst ``True) (← mkAppM ``eq_self #[a])
    for (x,y) in [(a,b),(b,a)] do
      if let some p ← proveLeCheap (mkNatAdd x (L 1)) y then
        let n := C ``Nat.ne_of_lt #[x,y,p]
        let n ← if x == a then pure n else mkAppM ``Ne.symm #[n]
        return ← done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e n)
    -- `x/n = 0` and the overflow test of a product.
    if lit? b == some 0 then
      if let some (x,d) := bin? a ``HDiv.hDiv then
        if let some D := lit? d then
          if 0 < D then
            return ← done (mkNatLT x d) (C ``div_eq_zero #[d,x,C ``lit_lt #[L 0,d,yes]])
    if let some (x,d) := bin? a ``HDiv.hDiv then
      if let some (z,m) := bin? x ``HMod.hMod then
        if let some (u,v) := bin? z ``HMul.hMul then
          if (lit? m).isSome then
            for (n,f,g) in [(``test_mul,u,v),(``test_mul',v,u)] do
              if d == g && b == f then
                if let some lt ← under f m then
                  let pf := C n #[m,u,v,lt]
                  let some (_,_,r) := (← inferType pf).eq? | return none
                  return ← done r pf
    return none
  return none
where
  /-- Only bounds and table look-ups: comparisons occur in every fact. -/
  proveLeCheap (a b : Expr) : M (Option Expr) := quickLe a b 1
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
