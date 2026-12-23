import Hence.Core.Tactic.Arith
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

/-- The high half of a product as computed with MULMOD. -/
def high? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (x,m) := bin? e ``HMod.hMod | return none
  unless lit? m == some EVM.modulus do return none
  let some (x,f) := bin? x ``HSub.hSub | return none
  let some (x,_) := bin? x ``HAdd.hAdd | return none
  let some (p,_) := flag? f | return none
  let some (mm,lo) := rel? p ``LT.lt | return none
  let some (n,k) := bin? mm ``HMod.hMod | return none
  unless lit? k == some (EVM.modulus-1) do return none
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

/-- One rewriting step at the root of a term whose parts are already normal. -/
def step (e : Expr) : M (Option Simp.Result) := do
  if e.hasLooseBVars then return none
  if let some (true?,h) := (← get).truths[e]? then
    return ← if true? then done (mkConst ``True) (mkApp2 (mkConst ``eq_true) e h)
      else done (mkConst ``False) (mkApp2 (mkConst ``eq_false) e h)
  if let some (x,m) := bin? e ``HMod.hMod then
    let some N := lit? m | return none
    if N = 0 then return none
    if let some lt ← under x m then return ← done x (C ``word_small #[m,x,lt])
    if let some (y,b) := bin? x ``HSub.hSub then
      if let some (a,w) := bin? y ``HAdd.hAdd then
        if lit? w == some N then
          let some lt ← under a m | return none
          if let some le ← proveLe b a then
            return ← done (mkNatSub a b) (C ``word_sub #[m,a,b,le,lt])
          return none
    -- Reduction of the parts is redundant under the outer one.
    if let some (y,k) := bin? x ``HMod.hMod then
      if k == m then return ← done x (C ``low_low #[m,y])
    let half (z : Expr) : Option Expr := match bin? z ``HMod.hMod with
      | some (y,k) => if k == m then some y else none
      | none => none
    if let some (a,b) := bin? x ``HAdd.hAdd then
      if let some a' := half a then
        return ← done (mkNatMod (mkNatAdd a' b) m) (C ``low_add_left #[m,a',b])
      if let some b' := half b then
        return ← done (mkNatMod (mkNatAdd a b') m) (C ``low_add_right #[m,a,b'])
    if let some (a,b) := bin? x ``HMul.hMul then
      if let some a' := half a then
        return ← done (mkNatMod (mkNatMul a' b) m) (C ``low_mul_left #[m,a',b])
      if let some b' := half b then
        return ← done (mkNatMod (mkNatMul a b') m) (C ``low_mul_right #[m,a,b'])
    if let some lt ← proveLt x m then return ← done x (C ``word_small #[m,x,lt])
    return none
  if let some (x,d) := bin? e ``HDiv.hDiv then
    if let some D := lit? d then
      if 0 < D then
        if let some lt ← under x d then return ← done (L 0) (C ``Nat.div_eq_of_lt #[x,d,lt])
    return none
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
