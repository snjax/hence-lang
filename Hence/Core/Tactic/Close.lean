import Hence.Core.Tactic.Wordwise
import Hence.Core.Tactic.Inverse
import Hence.Core.Tactic.Optima
import Hence.Core.Tactic.Stages
import Hence.Core.Tactic.Balance
import Hence.Core.Tactic.Pin
import Hence.Core.Tactic.Middle
import Hence.Core.Tactic.Payout
import Hence.Core.Tactic.Stocks
import Hence.Core.Tactic.Places
import Hence.Core.Tactic.Slope

/-! The driver: facts are normalized into the table, then the goal is reduced and closed. -/
namespace Hence.Core.Tactic
open Lean Meta

private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-! ### The table -/

/-- The greatest number whose power `k` is at most `n`. -/
def rootBound (k n : Nat) : Nat :=
  if k = 0 then 0 else (List.range (n.log2/k+1)).reverse.foldl (fun r i => if (r+2^i)^k ≤ n then r+2^i else r) 0

/-- A goal with a difference and its opposite, such as the square of a distance. One of the two is zero, and a fact
often says which one. -/
def opposite? (t : Expr) : M (Option (Expr × Expr)) := do
  let found ← IO.mkRef (#[] : Array Expr)
  t.forEach fun e => do if !e.hasLooseBVars && (bin? e ``HSub.hSub).isSome then found.modify (·.push e)
  let all ← found.get
  for e in all do
    let some (a,b) := bin? e ``HSub.hSub | continue
    unless all.any fun e' => (bin? e' ``HSub.hSub).any fun (a',b') => a' == b && b' == a do continue
    if a == b then continue
    let some le ← proveLe a b | continue
    let put (v : Expr) := t.replace fun x => if x == e then some v else none
    let motive ← withLocalDeclD `v (mkConst ``Nat) fun v => mkLambdaFVars #[v] (put v)
    return some (put (mkNatLit 0),← mkCongrArg motive (mkApp3 (mkConst ``Nat.sub_eq_zero_of_le) a b le))
  return none

mutual
/-- Records `a ≤ b` and what follows for the parts of both sides. -/
partial def order (a b pf : Expr) (depth : Nat := 6) : M Unit := do
  if depth = 0 then return
  if (lit? a).isSome && (lit? b).isSome then return
  if lit? a == some 0 then return
  let old := (← get).above.getD a #[]
  if old.any (·.1 == b) then return
  -- A number that is no better than the bound so far changes nothing. While the table is built again, the bounds
  -- are kept, and one that is asked for too early would stay.
  let asks := (← get).gathering && !(← get).keep
  let upper : Bool ← match lit? b with
    | some B => if asks then pure !(← hi a).any (·.1 ≤ B) else pure true
    | none => pure true
  let lower : Bool ← match lit? a with
    | some A => if asks then pure ((← lo b).1 < A) else pure true
    | none => pure true
  modify fun s => {s with
    above := s.above.insert a (old.push (b,pf))
    below := s.below.insert b ((s.below.getD b #[]).push (a,pf))
    hi := if s.keep then s.hi else {}
    lo := if s.keep then s.lo else {}
    touched := s.touched ++ (if upper then #[(true,a)] else #[]) ++ (if lower then #[(false,b)] else #[])}
  orderParts a b pf depth

/-- What `a ≤ b` says about the parts of both sides, with the bounds known so far. -/
partial def orderParts (a b pf : Expr) (depth : Nat) : M Unit := do
  if let some (x,y) := bin? a ``HAdd.hAdd then
    if (lit? x).isNone then order x b (C ``part_left #[x,y,b,pf]) (depth-1)
    if (lit? y).isNone then order y b (C ``part_right #[x,y,b,pf]) (depth-1)
  if let some (x,k) := bin? a ``HPow.hPow then
    if let (some (n+1),none) := (lit? k,lit? x) then
      if let some (B,q) ← hi b then
        let R := rootBound (n+1) B
        order x (L R) (C ``power_hi #[x,k,b,L B,L R,pf,q,yes]) (depth-1)
  if let some (x,y) := bin? a ``HMul.hMul then
    let bound ← hi b
    if let some (_,k) := chain? a then
      if let some (B,q) := bound then
        let R := rootBound (k+1) B
        order x (L R) (C ``chain_hi #[x,L k,b,L B,L R,pf,q,yes]) (depth-1)
    for (left,u,v) in [(true,x,y),(false,y,x)] do
      if (lit? u).isSome then continue
      let (k,p) ← lo v
      if k = 0 then continue
      if let some (B,q) := bound then
        let pf := C (if left then ``factor_left else ``factor_right) #[x,y,b,L k,L B,L (B/k),pf,p,q,yes,yes]
        order u (L (B/k)) pf (depth-1)
      let one := C ``lo_weaken #[v,L k,L 1,p,yes]
      if (lit? b).isNone then
        order u b (C (if left then ``factor_left' else ``factor_right') #[x,y,b,pf,one]) (depth-1)
  if let some (x,y) := bin? a ``HDiv.hDiv then
    let (k,p) ← lo y
    if 0 < k then
      if let some (K,q) ← hi y then
        if let some (B,r) ← hi b then
          let M := B*K+(K-1)
          order x (L M) (C ``quotient_hi #[x,y,b,L B,L K,L M,pf,r,q,
            C ``lo_weaken #[y,L k,L 1,p,yes],yes]) (depth-1)
  let (k,p) ← lo a
  let one := C ``lo_weaken #[a,L k,L 1,p,yes]
  if let some (x,y) := bin? b ``HMul.hMul then
    if 0 < k then
      if (lit? x).isNone then order (L 1) x (C ``product_left #[x,y,a,pf,one]) (depth-1)
      if (lit? y).isNone then order (L 1) y (C ``product_right #[x,y,a,pf,one]) (depth-1)
  if let some (x,y) := bin? b ``HSub.hSub then
    order a x (C ``minuend #[x,y,a,pf]) (depth-1)
    if 0 < k then order y x (C ``subtrahend #[x,y,a,pf,one]) (depth-1)
  if let some (x,y) := bin? b ``HDiv.hDiv then
    order a x (C ``dividend #[x,y,a,pf]) (depth-1)
    if 0 < k then
      order y x (C ``divisor #[x,y,a,pf,one]) (depth-1)
      order (L 1) y (C ``divisor_pos #[x,y,a,pf,one]) (depth-1)
end

/-- Opaque terms: everything that arithmetic does not look into. -/
def opaque? (e : Expr) : Bool :=
  !(lit? e).isSome && !(e.isAppOfArity ``ite 5) && !(e.isAppOfArity ``EVM.flag 2) &&
  !(e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HSub.hSub 6 ||
    e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HPow.hPow 6 ||
    e.isAppOfArity ``HAnd.hAnd 6 || e.isAppOfArity ``HOr.hOr 6 || e.isAppOfArity ``HXor.hXor 6 ||
    e.isAppOfArity ``Min.min 4 || e.isAppOfArity ``Max.max 4)

/-- An equation for an opaque term is its definition, unless that would be circular. -/
def define (a b pf : Expr) : M Unit := do
  for (v,t,flip) in [(a,b,false),(b,a,true)] do
    if opaque? v && !(← get).defs.contains v then
      unless reaches (← get).defs v t 40 do
        let pf ← if flip then mkEqSymm pf else pure pf
        modify fun s => {s with defs := s.defs.insert v (t,pf), touched := (s.touched.push (true,v)).push (false,v)}
        return
where
  reaches (defs : ExprMap (Expr × Expr)) (v t : Expr) : Nat → Bool
    | 0 => true
    | n+1 => (t.find? (· == v)).isSome ||
      defs.fold (fun acc u (body,_) => acc || ((t.find? (· == u)).isSome && reaches defs v body n)) false

/-- One of two values, which are not both literals. Written out, both of them and the condition would stand in every
term that uses the word. -/
def isChoice (e : Expr) : Bool :=
  e.isAppOfArity ``ite 5 && (e.getArg! 0).isConstOf ``Nat && !((lit? (e.getArg! 3)).isSome && (lit? (e.getArg! 4)).isSome)

/-- A quotient by an unknown number. Written out, it brings both of its numbers into every term that uses the word.
The high word of a quotient has a divisor with a literal factor, and a division in two words begins with the lowest bit
of its divisor. Such words are parts of a quotient. With names they would not be put together again. -/
def isShare (e : Expr) : Bool := (bin? e ``HDiv.hDiv).any fun (n,d) => (lit? n).isNone && (lit? d).isNone &&
  (d.find? fun x => x.isAppOfArity ``HAnd.hAnd 6 ||
    (bin? x ``HMul.hMul).any fun (a,b) => (lit? a).isSome || (lit? b).isSome).isNone

/-- `v = t` in either order, if the word `v` keeps its name because `t` is a choice. -/
def names? (a b pf : Expr) : M (Option (Expr × Expr × Expr)) := do
  let s ← get
  for (v,t,flip) in [(a,b,false),(b,a,true)] do
    if v.isFVar && (s.names && isChoice t || s.shares && isShare t) && !s.defs.contains v && !t.containsFVar v.fvarId! && s.named[t]?.all (·.1 == v) then
      return some (v,t,← if flip then pure pf else mkEqSymm pf)
  return none

/-- The word that has a name for the choice `t` already, if `t` is only written in another order. The code adds an
amount to a balance and the specification the balance to the amount. With a name for each of the two the products that
use them would have nothing in common. -/
def alike? (t : Expr) : M (Option (Expr × Expr)) := do
  let vars (e : Expr) := (collectFVars {} e).fvarSet
  let own := vars t
  for (t',(v,h)) in (← get).named do
    let others := vars t'
    if t' == t || own.size != others.size || own.any (!others.contains ·) then continue
    let ((x,y),_) ← (do return (← canonicalForm t,← canonicalForm t') : Mono.R (Expr × Expr)).run #[]
    unless x == y do continue
    let r ← canonical t
    let r' ← canonical t'
    unless r.expr == r'.expr || (← withReducibleAndInstances <| isDefEq r.expr r'.expr) do continue
    return some (v,← mkEqTrans (← r.getProof) (← mkEqTrans (← mkEqSymm (← r'.getProof)) h))
  return none

theorem named_le {n d v : Nat} (h : n/d = v) : v*d ≤ n := h ▸ Nat.div_mul_le_self n d
theorem named_lt {n d v l : Nat} (h : n/d = v) (low : l ≤ d) (pos : Nat.blt 0 l = true) : n+1 ≤ v*d+d := by
  have p : 0 < d := Nat.lt_of_lt_of_le (by simpa using pos) low
  subst h
  have a := Nat.div_add_mod n d
  have b := Nat.mod_lt n p
  rw [Nat.mul_comm (n/d) d]; omega
theorem le_of_no_difference {x y : Nat} (h : x-y = 0) : x ≤ y := Nat.sub_eq_zero_iff_le.mp h
theorem lt_of_difference {x y : Nat} (h : ¬x-y = 0) : y+1 ≤ x := by omega

/-- Records a normalized fact. The bounds stay valid while it is taken apart: to forget them after each of its parts
costs more than a new table of all facts. -/
def record (p pf : Expr) : M Unit := do
  let kept := (← get).keep
  let forget (keep : Bool) : M Unit := unless kept do modify ({· with hi := {}, lo := {}, keep})
  forget true
  match p.not? with
  | some q =>
    let sides := match eq? q with | some (a,b) => #[q,a,b] | none => #[q]
    modify fun s => {s with truths := s.truths.insert q (false,pf), touched := s.touched ++ sides.map ((true,·)) ++ sides.map ((false,·))}
  | none => modify fun s => {s with truths := s.truths.insert p (true,pf), touched := s.touched.push (true,p)}
  if let some (a,b) := rel? p ``LE.le then order a b pf
  if let some (a,b) := rel? p ``LT.lt then
    if let some n := lit? b then
      if 0 < n then order a (L (n-1)) (C ``pred_hi #[a,b,L (n-1),pf,yes])
    else
      order (L 1) b (C ``lt_one #[a,b,pf])
      if let some (B,q) ← hi b then
        if 0 < B then order a (L (B-1)) (C ``lt_hi #[a,b,L B,L (B-1),pf,q,yes])
      order a b (C ``Nat.le_of_lt #[a,b,pf])
    match lit? a with
    | some n => order (L (n+1)) b pf
    | none => order (mkNatAdd a (L 1)) b pf
  if let some (a,b) := eq? p then
    match ← (if (← get).names || (← get).shares then names? a b pf else pure none) with
    | some (v,t,h) =>
      if let some (v',h') ← alike? t then define v v' (← mkEqTrans (← mkEqSymm h) h') else
      modify fun s => {s with named := s.named.insert t (v,h), normal := s.normal.filter fun e => (e.find? (nameable (({} : ExprMap (Expr × Expr)).insert t (v,h)))).isNone}
      if let some (n,d) := bin? t ``HDiv.hDiv then
        -- `h : t = v`. The two bounds say all about the quotient that its numbers do.
        order (mkNatMul v d) n (C ``named_le #[n,d,v,h])
        let (l,q) ← lo d
        if 0 < l then order (mkNatAdd n (L 1)) (mkNatAdd (mkNatMul v d) d) (C ``named_lt #[n,d,v,L l,h,q,yes])
    | none => define a b pf
    order a b (C ``Nat.le_of_eq #[a,b,pf])
    order b a (C ``Nat.le_of_eq #[b,a,← mkEqSymm pf])
    -- A difference that is zero is also a comparison. The fact stays an equation: as one it clears the difference out of
    -- all products, which the comparison would not do.
    if lit? b == some 0 then
      if let some (x,y) := bin? a ``HSub.hSub then
        if (lit? x).isNone && (lit? y).isNone then order x y (C ``le_of_no_difference #[x,y,pf])
  if let some q := p.not? then
    if let some (a,b) := eq? q then
      if lit? b == some 0 then
        order (L 1) a (C ``ne_one #[a,pf])
        if let some (x,y) := bin? a ``HSub.hSub then
          if (lit? x).isNone && (lit? y).isNone then order (mkNatAdd y (L 1)) x (C ``lt_of_difference #[x,y,pf])
      if lit? a == some 0 then order (L 1) b (C ``ne_one' #[b,pf])
      -- different numbers of which one is not above the other, as after a check for an underflow
      if (lit? a).isNone && (lit? b).isNone then
        let known (x y : Expr) := return (((← get).above.getD x #[]).find? (·.1 == y)).map (·.2)
        if let some h ← known a b then order (mkNatAdd a (L 1)) b (C ``less_of_ne #[a,b,h,pf])
        if let some h ← known b a then order (mkNatAdd b (L 1)) a (C ``less_of_ne' #[a,b,h,pf])
  forget false
  -- a bound or an excluded value can leave an unknown with one value
  let sides := (rel? p ``LE.le) <|> (rel? p ``LT.lt) <|> (p.not?.bind eq?)
  if let some (a,b) := sides then
    let x := if (lit? b).isSome then a else b
    if (lit? a).isSome != (lit? b).isSome && opaque? x && !(← get).defs.contains x then
      if let some (n,pf) ← pin? order x then define x (L n) pf

/-! ### Normal form -/

/-- Records an assumption for a part of a term. Only the parts of a conjunction are followed. -/
private partial def assume (p pf : Expr) : M Unit := do
  match p with
  | .app (.app (.const ``And _) a) b =>
    assume a (mkApp3 (mkConst ``And.left) a b pf)
    assume b (mkApp3 (mkConst ``And.right) a b pf)
  | _ =>
    restrict p
    modify fun s => {s.afterAssumption p with facts := s.facts.push pf, hi := {}, lo := {}, normal := {}}
    record p pf

/-- A term that can lose something under an assumption. -/
private def reducible (e : Expr) : Bool := !e.hasLooseBVars && (e.find? fun t =>
  (bin? t ``HMod.hMod).any (fun (_,m) => (lit? m).isSome) || (bin? t ``HSub.hSub).isSome).isSome

/-- Two conditions about the same unknown. -/
private def related (p q : Expr) : Bool :=
  !p.hasLooseBVars && !q.hasLooseBVars && (let us := linearAtoms p; (linearAtoms q).any us.contains)

private def negation (p : Expr) : Expr × Expr :=
  -- The negation of `p` in normal form, with a proof of `¬p → q` as a function of `¬p`.
  match rel? p ``LE.le with
  | some (a,b) => (mkNatLE (mkNatAdd b (L 1)) a,C ``Nat.lt_of_not_le #[a,b])
  | none => match rel? p ``LT.lt with
    | some (a,b) => (mkNatLE b a,C ``Nat.le_of_not_lt #[a,b])
    | none => match p.not? with
      -- `x = 0` says what `x` is, `¬¬x = 0` would only be another name for it.
      | some q => (q,mkApp (mkConst ``Classical.not_not) q |> mkApp3 (mkConst ``Iff.mp) (mkNot p) q)
      | none => (mkNot p,.lam `h (mkNot p) (.bvar 0) .default)

/-- The reason when values of the unknowns contradict a goal. -/
def falsifiedReason : String := "false for some values"

private theorem lt_offset {a b c : Nat} (h : a+1 = c) : (a < b) = (c ≤ b) := h ▸ rfl

private theorem less_more {a c k l m : Nat} (h : Nat.beq (l+m) k = true) : a+k-(c+l) = a+m-c := by
  have := Nat.eq_of_beq_eq_true h; omega
private theorem less_fewer {a c k l m : Nat} (h : Nat.beq (k+m) l = true) : a+k-(c+l) = a-(c+m) := by
  have := Nat.eq_of_beq_eq_true h; omega
private theorem less_same (a c k : Nat) : a+k-(c+k) = a-c := Nat.add_sub_add_right a k c

private theorem first_more {a k l m : Nat} (h : Nat.beq (l+m) k = true) : k+a-l = a+m := by
  have := Nat.eq_of_beq_eq_true h; omega
private theorem first_fewer {a k l m : Nat} (h : Nat.beq (k+m) l = true) : k+a-l = a-m := by
  have := Nat.eq_of_beq_eq_true h; omega

/-- Takes the same constant from both sides of a difference. The simplifier has the same rule, but leaves the
difference of the constants to the kernel, which counts to them. It also does not see a constant that stands first, as
in `(10000+30*a-1)/10000`. Inside of a product this has to be the same number as `(30*a+9999)/10000`. -/
private def offsets (e : Expr) : Option Simp.Result := do
  let (x,y) ← bin? e ``HSub.hSub
  let (a,k') ← bin? x ``HAdd.hAdd
  if let (some k,some l) := (lit? a,lit? y) then
    let yes := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
    if l ≤ k then
      let m := mkNatLit (k-l)
      return {expr := mkNatAdd k' m, proof? := mkAppN (.const ``first_more []) #[k',a,y,m,yes]}
    let m := mkNatLit (l-k)
    return {expr := mkNatSub k' m, proof? := mkAppN (.const ``first_fewer []) #[k',a,y,m,yes]}
  let (c,l') ← bin? y ``HAdd.hAdd
  let (k,l) := (← lit? k',← lit? l')
  let yes := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
  if k = l then return {expr := mkNatSub a c, proof? := mkApp3 (.const ``less_same []) a c k'}
  if l < k then
    let m := mkNatLit (k-l)
    return {expr := mkNatSub (mkNatAdd a m) c, proof? := mkAppN (.const ``less_more []) #[a,c,k',l',m,yes]}
  let m := mkNatLit (l-k)
  return {expr := mkNatSub a (mkNatAdd c m), proof? := mkAppN (.const ``less_fewer []) #[a,c,k',l',m,yes]}

/-- Takes the same constant from both sides of an inequality. The rules for `n+1` would take it away
one by one, and for an offset such as the seconds of a day they do not come to an end. -/
private def cancelled (e : Expr) : SimpM (Option Simp.Result) := do
  let offset? (e : Expr) : Option (Expr × Nat) := do
    let (a,k) ← bin? e ``HAdd.hAdd
    return (a,← lit? k)
  let far (e : Expr) := (offset? e).any (·.2 > 1)
  let some (a,b) := rel? e ``LE.le <|> rel? e ``LT.lt | return none
  let two := e.appFn!.appFn!
  if let some (a',h) ← joined? a then
    return some {expr := mkApp2 two a' b, proof? := ← mkCongrFun (← mkCongrArg two h) b}
  if let some (b',h) ← joined? b then
    return some {expr := mkApp2 two a b', proof? := ← mkCongrArg (mkApp two a) h}
  unless far a && ((offset? b).isSome || (lit? b).isSome) || far b && ((offset? a).isSome || (lit? a).isSome) do return none
  let mut r : Simp.Result := {expr := e}
  if e.isAppOf ``LT.lt then
    let some (c,h) := (match offset? a, lit? a with
      | some (x,k),_ => some (mkNatAdd x (mkNatLit (k+1)),mkApp3 (.const ``Nat.add_assoc []) x (mkNatLit k) (mkNatLit 1))
      | _,some k => some (mkNatLit (k+1),mkApp2 (.const ``Eq.refl [1]) Nat.mkType (mkNatLit (k+1)))
      | _,_ => none) | return none
    let h ← mkExpectedTypeHint h (mkNatEq (mkNatAdd a (mkNatLit 1)) c)
    r := {expr := mkNatLE c b, proof? := mkApp4 (.const ``lt_offset []) a b c h}
  match ← countedLe r.expr with
  | .done r' | .visit r' | .continue (some r') => return some (← r.mkEqTrans r')
  | .continue none => return none

mutual
private partial def normalizeWith (ref : ST.Ref IO.RealWorld State) (e : Expr) : MetaM Simp.Result := do
  let some ext ← getSimpExtension? `word_simp | throwError "word_simp is not registered"
  let ctx ← Simp.mkContext {implicitDefEqProofs := false} #[← ext.getTheorems] (← getSimpCongrTheorems)
  let base := Simp.mkDefaultMethodsCore #[← simprocs]
  let methods := {base with
    pre := fun e => do
      if let some (v,pf) := (← ref.get).known[e]? then
        return if (← ref.get).normal.contains v then .done {expr := v, proof? := pf} else .visit {expr := v, proof? := pf}
      if (← ref.get).normal.contains e then return .done {expr := e}
      -- As a flag before its comparison is rewritten: afterwards nobody sees that it is the carry of a sum.
      if let .app (.app (.app (.app (.app (.const ``ite _) t) p) d) x) y := e then
        if t.isConstOf ``Nat && lit? x == some 1 && lit? y == some 0 && !e.hasLooseBVars then
          return .visit {expr := mkApp2 (mkConst ``EVM.flag) p d, proof? := mkApp2 (mkConst ``ite_one_zero) p d}
      if let some r ← highHalf e ref then return .visit r
      if let some r ← carry e ref then return .visit r
      base.pre e
    post := fun e => do
      if let some r ← cancelled e then return .visit r
      if let some r := offsets e then return .visit r
      if let some r ← step e ref then return .visit r
      if let some r ← exactQuotient e ref then return .visit r
      match ← base.post e with
      | .done r => if r.expr != e then return .done r
      | .visit r => if r.expr != e then return .visit r
      | .continue r => if let some r := r then if r.expr != e then return .continue r
      if let some r ← conditional ref e then return .visit r
      ref.modify fun s => {s with normal := s.normal.insert e}
      return .continue }
  return (← Simp.main (← instantiateMVars e) ctx {} methods).1

/-- The second part of a conjunction is read under the first one, the second part of a
disjunction under the negation of the first one, and the sides of a choice under its condition. -/
private partial def conditional (ref : ST.Ref IO.RealWorld State) (e : Expr) : MetaM (Option Simp.Result) := do
  let result (e pf : Expr) : Simp.Result := {expr := e, proof? := pf}
  match e with
  | .app (.app (.const ``And _) p) q =>
    if reducible q then
      if let some (q',pf) ← under' ref p p (.lam `h p (.bvar 0) .default) q then
        return some (result (mkAnd p q') (← mkAppM ``and_under #[pf]))
    if reducible p then
      if let some (p',pf) ← under' ref q q (.lam `h q (.bvar 0) .default) p then
        return some (result (mkAnd p' q) (← mkAppM ``and_under' #[pf]))
    return none
  | .app (.app (.const ``Or _) p) q =>
    if reducible q then
      let (n,to) := negation p
      if let some (q',pf) ← under' ref (mkNot p) n to q then
        return some (result (mkOr p q') (← mkAppM ``or_under #[pf]))
    if related p q then
      let (n,to) := negation p
      if let some (q',pf) ← under' ref (mkNot p) n to q then
        return some (result (mkOr p q') (← mkAppM ``or_under #[pf]))
      -- A part that implies the other one goes, and so does a part that never holds.
      if let some (q',pf) ← under' ref p p (.lam `h p (.bvar 0) .default) q true then
        if q'.isConstOf ``True then return some (result q (← mkAppM ``or_drop #[pf]))
      if let some (p',pf) ← under' ref q q (.lam `h q (.bvar 0) .default) p true then
        if p'.isConstOf ``True then return some (result p (← mkAppM ``or_drop' #[pf]))
    return none
  | .app (.app (.app (.app (.app (.const ``ite _) t) c) d) a) b =>
    unless t.isConstOf ``Nat do return none
    if reducible a then
      if let some (a',pf) ← under' ref c c (.lam `h c (.bvar 0) .default) a then
        return some (result (← mkAppOptM ``ite #[t,c,d,a',b]) (mkAppN (mkConst ``ite_under) #[c,d,a,a',b,pf]))
    if reducible b then
      let (n,to) := negation c
      if let some (b',pf) ← under' ref (mkNot c) n to b then
        return some (result (← mkAppOptM ``ite #[t,c,d,a,b']) (mkAppN (mkConst ``ite_under') #[c,d,a,b,b',pf]))
    return none
  | _ => return none

/-- `q = q'` under `p`, as a function of `p`. The table learns `n`, which `to` derives from `p`. `rare` asks also if no
choice of values at hand satisfies `p`: there are only a few, so that says little about `p`. -/
private partial def under' (ref : ST.Ref IO.RealWorld State) (p n to q : Expr) (rare := false) : MetaM (Option (Expr × Expr)) :=
  withLocalDeclD `h p fun h => do
    ref.modify fun s => {s with arrived := s.arrived.insertIfNew n s.arrived.size}
    let s ← ref.get
    let question := s.reading n q
    if s.fruitless.contains question then return none
    let r ← try
        (assume n (to.beta #[h])) ref
        ref.modify ({· with inside := true, assumed := n :: s.assumed})
        -- An assumption without a model hardly ever occurs, and little is gained under it.
        if !rare && !s.models.isEmpty && (← ref.get).models.isEmpty then pure {expr := q} else
        normalizeWith ref q
      finally
        -- What is open under the assumption is open without it.
        let inner ← ref.get
        ref.set {s with
          asked := inner.asked.fold (fun m q r => if r.isNone then m.insert q none else m) s.asked
          arrived := inner.arrived
          fruitless := inner.fruitless}
    if r.expr == q then
      ref.modify fun s => {s with fruitless := s.fruitless.insert question}
      return none
    return some (r.expr,← mkLambdaFVars #[h] (← r.getProof))
end

def normalize (e : Expr) : M Simp.Result := fun ref => normalizeWith ref e

/-! ### Facts -/

/-- The first simple statement of a condition. Without it the case `¬(p ∧ q)` would decide neither part. -/
partial def firstAtom (p : Expr) : Expr :=
  match p with
  | .app (.app (.const ``And _) a) _ => firstAtom a
  | .app (.app (.const ``Or _) a) _ => firstAtom a
  | .app (.const ``Not _) a => firstAtom a
  | _ => p

/-- A simple condition inside a flag or a conditional value, without conditions of its own. The outer ones come
first: with them the inner ones disappear or remain in one case only. -/
partial def condition? (e : Expr) : Option Expr := Id.run do
  let isCond (e : Expr) := (e.isAppOfArity ``EVM.flag 2 || e.isAppOfArity ``ite 5) && !e.hasLooseBVars
  let some c := e.find? isCond | return none
  let c := if c.isAppOf ``ite then c.getArg! 1 else c.getArg! 0
  return some ((condition? c).getD (firstAtom c))

/-- Rebuilds the table from all facts. Later facts can refine what earlier ones imply. -/
def rebuild : M Unit := do
  modify fun s => {s with
    above := {}, below := {}, truths := {}, named := {}, keep := true
    defs := s.eqs.foldl (fun m (v,t,pf) => m.insert v (t,pf)) {}}
  for f in (← get).facts do record (← inferType f) f
  modify ({· with hi := {}, lo := {}})
  -- a bound can come after the fact that needs it
  let bounded := fun (e : Expr) => [``HMul.hMul,``HDiv.hDiv,``HPow.hPow,``HSub.hSub].any fun f => e.isAppOfArity f 6
  for (a,bs) in (← get).above.toList do
    for (b,pf) in bs do
      if bounded a || bounded b then orderParts a b pf 6
  for f in (← get).facts do record (← inferType f) f
  modify ({· with hi := {}, lo := {}, keep := false})

/-- What the loop of a power says once no factor is missing. -/
def powerExit? (p pf : Expr) : M (Option Expr) := do
  let some (rule,l) := if p.isAppOfArity ``Math.Power.Inv 4 then some (``Math.Power.exit,p.getArg! 3)
    else if p.isAppOfArity ``Math.Power.Capped 6 then some (``Math.Power.capped_end,p.getArg! 5) else none | return none
  let r ← normalize l
  unless lit? r.expr == some 0 do return none
  let zero ← match r.proof? with
    | some z => pure z
    | none => mkEqRefl (mkNatLit 0)
  return some (← mkAppM rule #[pf,← mkExpectedTypeHint zero (mkNatEq l (mkNatLit 0))])

/-- `¬a/m = b/m ∨ a%m ≤ b%m`, in either order and with either side of the equation first: the parts, the rule that
joins it with `a/m ≤ b/m`, and the proof as the rule wants it. -/
private def lowParts? (p pf : Expr) : Option (Expr × Expr × Expr × Name × Expr) := do
  let .app (.app (.const ``Or _) l) r := p | none
  let (e,low,pf) ← match l,r with
    | .app (.const ``Not _) e,_ => some (e,r,pf)
    | _,.app (.const ``Not _) e => some (e,l,mkApp3 (mkConst ``Or.symm) l r pf)
    | _,_ => none
  let (x,y) ← eq? e
  let (r,s) ← rel? low ``LE.le
  let (a,m) ← bin? r ``HMod.hMod
  let (b,m') ← bin? s ``HMod.hMod
  guard (m == m' && (lit? m).any (0 < ·))
  let up := mkNatDiv a m
  let vp := mkNatDiv b m
  let rule ← if x == up && y == vp then some ``lex_join else if x == vp && y == up then some ``lex_join' else none
  return (a,b,m,rule,pf)

/-- `a ≤ b` from two facts, one about the low parts and one about the high parts. This is one of them, and the other
one is known: it is returned as well. -/
def wholeNumbers? (p pf : Expr) : M (Option (Expr × Expr × Expr)) := do
  let whole (a b m : Expr) (rule : Name) (high low : Expr) :=
    (mkNatLE a b,mkAppN (mkConst rule) #[m,a,b,mkApp3 (mkConst ``lit_lt) (mkNatLit 0) m yes,high,low])
  if let some (a,b,m,rule,low) := lowParts? p pf then
    let high := mkNatLE (mkNatDiv a m) (mkNatDiv b m)
    for f in (← get).facts do if (← inferType f) == high then return some (f,whole a b m rule f low)
  let some (u,v) := rel? p ``LE.le | return none
  let (some (a,m),some (b,m')) := (bin? u ``HDiv.hDiv,bin? v ``HDiv.hDiv) | return none
  unless m == m' do return none
  for f in (← get).facts do
    let some (a',b',m',rule,low) := lowParts? (← inferType f) f | continue
    if a' == a && b' == b && m' == m then return some (f,whole a b m rule pf low)
  return none

/-- Remembers what stands in place of the fact `f` since the state `old`: the new facts, and what the new form was found with. -/
def noteGone (f : Expr) (old : State) (proof? : Option Expr) : M Unit := do
  let s ← get
  let new := (s.facts ++ s.eqs.map (·.2.2)).filter fun h => h.isFVar && !old.facts.contains h && old.eqs.all (·.2.2 != h)
  let used ← match proof? with
    | some pf => pure ((collectFVars {} (← instantiateMVars pf)).fvarIds.map mkFVar)
    | none => pure #[]
  modify fun s => {s with gone := s.gone.push (f,new ++ used)}

/-- An integer combination: atoms with their factors, and the constant. -/
partial def combination (e : Expr) (k : Int) (acc : Array (Expr × Int) × Int) : Array (Expr × Int) × Int := Id.run do
  if let some n := lit? e then return (acc.1,acc.2 + k*n)
  if let some (a,b) := bin? e ``HAdd.hAdd then return combination b k (combination a k acc)
  if let some (a,b) := bin? e ``HSub.hSub then return combination b (-k) (combination a k acc)
  if let some (a,b) := bin? e ``HMul.hMul then
    if let some n := lit? a then return combination b (k*n) acc
    if let some n := lit? b then return combination a (k*n) acc
  match acc.1.findIdx? (·.1 == e) with
  | some i => return (acc.1.modify i fun (a,n) => (a,n+k),acc.2)
  | none => return (acc.1.push (e,k),acc.2)

/-- The words of a number of several words, if the equation `p` gives them. -/
def placesOf? (p pf : Expr) : M (Option (Expr × Array (Expr × Expr))) := do
  let some (a,b) := eq? p | return none
  if (bin? a ``HAdd.hAdd).isNone && (bin? b ``HAdd.hAdd).isNone then return none
  let (terms,c) := combination b (-1) (combination a 1 (#[],0))
  let defs := (← get).defs
  places pf (terms.filter (·.2 != 0)) c fun v => v.isFVar && !defs.contains v

theorem small_quotient {a b m s : Nat} (h : a/m < b/s) (some : Nat.blt 0 m = true) (e : Nat.beq (s*(m/s)) m = true) : a/b < m/s := by
  have e := Nat.eq_of_beq_eq_true e
  have pos : 0 < m := by simpa [Nat.blt_eq] using some
  apply Nat.div_lt_of_lt_mul
  have x := (Nat.div_lt_iff_lt_mul pos).mp h
  have y := Nat.mul_le_mul_right (m/s) (Nat.div_mul_le_self b s)
  calc a < b/s*m := x
    _ = b/s*(s*(m/s)) := by rw [e]
    _ = b/s*s*(m/s) := by rw [Nat.mul_assoc]
    _ ≤ b*(m/s) := y

/-- The high word of a number is below a part of another one. Then the quotient of the two is small. -/
private def smallQuotient? (p pf : Expr) : Option (Expr × Expr) := do
  let (u,v) ← rel? p ``LT.lt
  let ((a,m),(b,s)) := (← bin? u ``HDiv.hDiv,← bin? v ``HDiv.hDiv)
  let (M,S) := (← lit? m,← lit? s)
  guard (0 < S && 0 < M && M % S == 0 && (lit? b).isNone)
  let yes := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
  let h := mkAppN (.const ``small_quotient []) #[a,b,m,s,pf,yes,yes]
  return (mkNatLT (mkNatDiv a b) (mkNatDiv m s),h)

theorem moved_lt {x k m c : Nat} (h : (x+k)%m < c) (lt : x < m) (le : Nat.ble k m = true) : x < c+(m-k) := by
  have le := Nat.le_of_ble_eq_true le
  have e := Nat.div_add_mod (x+k) m
  have : (x+k)/m ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have := Nat.mul_le_mul_left m this
  omega
theorem moved_le {x k m c : Nat} (h : (x+k)%m ≤ c) (lt : x < m) (le : Nat.ble k m = true) : x < c+1+(m-k) :=
  moved_lt (Nat.lt_succ_of_le h) lt le

/-- A number that was made smaller by `m-k` in words of size `m` is below a small bound. The subtraction can have wrapped,
but the number itself is small in both cases. -/
private def beforeMove? (p pf : Expr) : M (Option (Expr × Expr)) := do
  let found := (rel? p ``LT.lt).map (·,``moved_lt,0) <|> (rel? p ``LE.le).map (·,``moved_le,1)
  let some ((y,c),rule,more) := found | return none
  let some (s,m) := bin? y ``HMod.hMod | return none
  let some (x,k) := bin? s ``HAdd.hAdd | return none
  let some (C,M) := return (← lit? c,← lit? m) | return none
  let (x,k,h) ← match lit? k,lit? x with
    | some _,none => pure (x,k,pf)
    | none,some _ =>
      let turned ← mkCongrArg (.lam `n (mkConst ``Nat) (mkNatMod (.bvar 0) m) .default) (mkApp2 (mkConst ``Nat.add_comm) x k)
      pure (k,x,← mkExpectedTypeHint (← mkEqMP (← mkCongrArg
        (.lam `n (mkConst ``Nat) ((if more = 0 then mkNatLT else mkNatLE) (.bvar 0) c) .default) turned) pf)
        ((if more = 0 then mkNatLT else mkNatLE) (mkNatMod (mkNatAdd k x) m) c))
    | _,_ => return none
  let some K := lit? k | return none
  -- only news if the bound is well below the size of the word
  unless M/2 < K && K ≤ M && C+(M-K) < M/2 do return none
  let some small ← under x m | return none
  let yes := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
  return some (mkNatLT x (mkNatLit (C+more+(M-K))),
    ← mkExpectedTypeHint (mkAppN (.const rule []) #[x,k,m,c,h,small,yes]) (mkNatLT x (mkNatLit (C+more+(M-K)))))

/-- Notes that the code computes both halves of `x`, in the form in which the rule for `x%2^256` meets it: there the factors
have no reductions of their own. -/
private def markLong (x : Expr) : M Unit := do
  let mut x := x
  for _ in [0:4] do
    let y := (← normalize x).expr
    modify fun s => {s with long := s.long.insert y}
    let some (y,_) ← strip (L EVM.modulus) y | break
    x := y

/-- Adds a proved proposition. The result is `none` if it closes the goal. -/
partial def learn (g : MVarId) (p pf : Expr) (norm := true) : M (Option MVarId) := g.withContext do
  let mut p ← instantiateMVars p
  let mut pf := pf
  if norm then
    if let some (x,_) := (eq? p).bind fun (_,e) => bin? e ``HMod.hMod then
      if (← get).halves.contains x then markLong x
    -- a number compared by its words stays whole
    if let (.app (.app (.const ``And _) a) b,none) := (p,← arranged p) then
      let some g ← learn g a (mkApp3 (mkConst ``And.left) a b pf) | return none
      return ← learn g b (mkApp3 (mkConst ``And.right) a b pf)
  if p.isAppOfArity ``Math.Top 2 || isLoopLaw p then
    modify fun s => {s with raw := s.raw.push (p,pf)}
    if p.isAppOf ``Math.Top then return some g
    if let some e ← powerExit? p pf then return ← learn g (← inferType e) e
    if p.isAppOfArity ``Math.Power.Inv 4 then return some g
    if p.isAppOfArity ``Math.Power.Capped 6 then
      let sizes ← mkAppM ``Math.Power.capped_sizes #[pf]
      return ← learn g (← inferType sizes) sizes
    let some p' ← unfoldDefinition? p | return some g
    return ← learn g p'.headBeta (← mkExpectedTypeHint pf p'.headBeta)
  -- A variable that a term read as an unknown changes this term when it gets a value. The fact that
  -- gives the value does not count.
  let normal := (← get).normal
  let fresh := match eq? p with
    | some (a,b) => [a,b].filter fun (e : Expr) => e.isFVar && !normal.contains e
    | none => []
  if norm then
    let r ← normalize p
    pf ← r.mkCast pf
    p := r.expr
  match p with
  | .const ``True _ => return some g
  | .const ``False _ => g.assign (← mkFalseElim (← g.getType) pf); return none
  | .app (.app (.const ``And _) a) b =>
    let some g ← learn g a (mkApp3 (mkConst ``And.left) a b pf) false | return none
    learn g b (mkApp3 (mkConst ``And.right) a b pf) false
  | .app (.app (.const ``Exists _) _) _ =>
    let (h,g) ← haveFact g `h p pf
    let #[s] ← g.cases h | throwError "unexpected cases"
    s.mvarId.withContext do
      let some h := s.fields.back? | return some s.mvarId
      learn s.mvarId (← inferType h) h
  | .app (.app (.const ``Math.IsMax _) P) x =>
    modify fun s => {s with normal := {}, fruitless := {}, optima := s.optima.push (true,P,x,pf)}
    learn g (P.beta #[x]) (← mkAppM ``And.left #[pf])
  | .app (.app (.const ``Math.IsMin _) P) x =>
    modify fun s => {s with normal := {}, fruitless := {}, optima := s.optima.push (false,P,x,pf)}
    learn g (P.beta #[x]) (← mkAppM ``And.left #[pf])
  | _ =>
    if let some (V,words) ← placesOf? p pf then
      -- A choice between two numbers gets a name first. Then every word is a part of one unknown.
      if (V.find? isChoice).isNone then
        let mut g := g
        for (e,h) in words do
          let some g' ← learn g e h | return none
          g := g'
        return some g
      let named := .lam `number (mkConst ``Nat) (mkNatEq (.bvar 0) V) .default
      let (h,g) ← haveFact g `h (mkApp2 (mkConst ``Exists [1]) (mkConst ``Nat) named)
        (mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Nat) named V (← mkEqRefl V))
      let #[s] ← g.cases h | throwError "unexpected cases"
      let #[n,h] := s.fields | throwError "unexpected fields"
      return ← s.mvarId.withContext do
        let some g ← learn s.mvarId (mkNatEq n V) h | return none
        let mut g := g
        for word in words do
          let (e,h) ← g.withContext <| withName V n h word
          let some g' ← learn g e h | return none
          g := g'
        return some g
    if let some (f,whole,h) ← wholeNumbers? p pf then
      let old ← get
      set {old with facts := old.facts.filter (· != f)}
      let some g ← learn g whole h | return none
      noteGone f old none
      return some g
    let next ← match smallQuotient? p pf <|> (← beforeMove? p pf) with
      | some (q,small) => learn g q small
      | none => pure (some g)
    let some g := next | return none
    let (h,g) ← haveFact g `h p pf
    g.withContext do
      let mut seen := true
      if let some (.fvar v,t) := eq? p then
        seen := false
        let s ← get
        unless s.names && isChoice t || s.shares && isShare t || s.defs.contains (.fvar v) || (t.find? fun e => e == .fvar v || s.defs.contains e).isSome do
          for f in s.facts do
            unless seen do seen := (← inferType f).containsFVar v
          unless seen do
            let normal := if fresh.contains (.fvar v) then (s.normal.erase p).erase (.fvar v) else {}
            set {s with normal, eqs := s.eqs.push (.fvar v,t,.fvar h), defs := s.defs.insert (.fvar v) (t,.fvar h)}
            return some g
        for f in (← get).facts do
          unless seen do seen := (← inferType f).containsFVar v
      let old := seen
      modify fun s => {s.afterFact p (fun _ => old) with facts := s.facts.push (.fvar h)}
      record p (.fvar h)
      reread
      return some g

/-- Runs `k` without one fact. A fact must not be used to simplify itself to `True`. -/
def withoutFact {α : Type} (f : Expr) (k : M α) : M α := do
  let s ← get
  set {s.withoutProofs with facts := s.facts.filter (· != f)}
  rebuild
  let a ← k
  let t ← get
  -- A choice of values that was found meanwhile satisfies all facts, and the next question may need it.
  set {s with failed := t.failed, models := if t.models.size > s.models.size then t.models else s.models}
  return a

/-- The normal form of a fact among the other facts, and the bounds that have to stand beside it. When a fact is taken out,
the bounds that were noted from it (`noteBound`, `orderDifferences`) stay, since to prove them again for each fact takes too
long. The same goes for the bounds from a fact that is gone and of which this one says a part. They do not get into the
context, so a fact that is simplified with them could count as known, and what it says would be lost. But the new form
and these bounds together say as much as the fact did. Only if nothing but `True` is left, the fact stays as it is. -/
def readAgain (f p : Expr) : M (Simp.Result × Array Expr) := do
  let r ← withoutFact f <| normalize p
  let some pf := r.proof? | return (r,#[])
  if r.expr == p then return (r,#[])
  let {eqs,raw,gone,facts,..} ← get
  -- a definition stays, whatever becomes of the fact that gave it
  let stays (h : Expr) : Bool := eqs.any (·.2.2 == h) || raw.any (·.2 == h)
  if stays f then return (r,#[])
  let mut own := #[f]
  let mut size := 0
  while size < own.size do
    size := own.size
    for (h,now) in gone do
      if !own.contains h && !stays h && now.any own.contains then own := own.push h
  let isOwn (e : Expr) : Bool := e.isFVar && own.contains e
  let pf ← instantiateMVars pf
  if (pf.find? isOwn).isNone then return (r,#[])
  if r.expr.isConstOf ``True then return ({expr := p},#[])
  let mut notes := #[]
  for h in facts do
    if h.isFVar then continue
    let note ← instantiateMVars h
    if (note.find? isOwn).isSome && (pf.find? (· == note)).isSome then notes := notes.push (h,note)
  -- a bound inside of the proof of another one follows from that
  let without (ns : Array (Expr × Expr)) := pf.replace fun e => if ns.any (·.2 == e) then some (mkConst ``True) else none
  let rest := without notes
  let all := notes
  notes := all.filter fun (_,note) => ((without (all.filter (·.2 != note))).find? (· == note)).isSome
  if (rest.find? isOwn).isSome then return ({expr := p},#[])
  return (r,notes.map (·.1))

/-- Puts the form that `readAgain` found in place of a fact, and the bounds beside it. The result is `none` if this closes
the goal. -/
def replaceFact (g : MVarId) (f : Expr) (r : Simp.Result) (notes : Array Expr) : M (Option MVarId) := do
  let old ← get
  set {old with facts := old.facts.filter fun h => h != f && !notes.contains h}
  let mut g := g
  for h in notes do
    let some g' ← learn g (← g.withContext <| inferType h) h false | return none
    g := g'
  let some g' ← learn g r.expr (← g.withContext <| r.mkCast f) false | return none
  noteGone f old r.proof?
  return some g'

/-- Whether `v` occurs in the value once the known definitions are written out. -/
def circular (v value : Expr) : M Bool :=
  return ((← normalize value).expr.find? (· == v)).isSome

/-- Finds an unknown in the linear equation `h`, the terms and the number of which add up to zero, that is
too large a part of its side unless it is zero. The outer result says whether there is one. -/
def absent (g : MVarId) (h : Expr) (terms : Array (Expr × Int)) (c : Int) :
    M (Option (Option MVarId)) := g.withContext do
  for (v,k) in terms do
    unless k.natAbs > 2^64 && opaque? v do continue
    if (← get).defs.contains v then continue
    -- the other side, without what is subtracted there
    let mut other := L (if decide (0 < k) == decide (0 < c) then 0 else c.natAbs)
    for (e,n) in terms do
      if e != v && decide (0 < k) != decide (0 < n) then
        other := mkNatAdd other (if n.natAbs = 1 then e else mkNatMul (L n.natAbs) e)
    let some small ← quickLe other (L (k.natAbs-1)) | continue
    let some h ← omega? [h,small] (mkNatEq v (L 0)) | continue
    return some (← learn g (mkNatEq v (L 0)) h)
  return none

/-- Reads a linear equation, or two opposite comparisons, as the value of its newest unknown, if that unknown also occurs in
a product or a quotient. Linear uses need no such help. -/
def express (g : MVarId) : M (Option MVarId) := g.withContext do
  let lctx ← getLCtx
  let facts := (← get).facts
  let props ← facts.mapM fun f => inferType f
  let mut deep : ExprSet := {}
  -- a proposition that is no comparison says nothing about products
  for p in props.push (← instantiateMVars (← g.getType)) do
    if numeric p then deep := (linearAtoms p).fold (·.insert ·) deep
  let shaped := deep.toArray.filter fun e => !e.isFVar && !e.isForall && !(e.isAppOfArity ``Not 1)
  let mut products := #[]
  for e in shaped do
    unless e.hasLooseBVars do
      if (← whnfR (← inferType e)).isConstOf ``Nat then products := products.push e
  let age (e : Expr) := (collectFVars {} e).fvarIds.foldl (fun m v => max m ((lctx.find? v).elim 0 (·.index+1))) 0
  let mut g := g
  let mut equations := #[]
  for (h,p) in facts.zip props do
    if let some (a,b) := eq? p then
      if (bin? a ``HAdd.hAdd).isSome || (bin? a ``HSub.hSub).isSome || (bin? b ``HAdd.hAdd).isSome ||
        (bin? b ``HSub.hSub).isSome then equations := equations.push (h,p,a,b)
      if let some (x,y) := bin? a ``HSub.hSub then
        if lit? b == some 0 && x != y && (lit? x).isNone && (lit? y).isNone then
          if let some q := listed (← get).above y x then
            equations := equations.push (mkAppN (mkConst ``Nat.le_antisymm) #[x,y,mkAppN (mkConst ``le_of_no_difference) #[x,y,h],q],mkNatEq x y,x,y)
    -- Two opposite comparisons are an equation too.
    if let some (a,b) := rel? p ``LE.le then
      if (lit? a).isSome || (lit? b).isSome || a == b then continue
      if let some q := listed (← get).above b a then
        equations := equations.push (mkAppN (mkConst ``Nat.le_antisymm) #[a,b,h,q],mkNatEq a b,a,b)
  for (h,p,a,b) in equations do
    let (terms,c) := combination b (-1) (combination a 1 (#[],0))
    let terms := terms.filter (·.2 != 0)
    -- An unknown that counts for more than the other side of the equation can be is zero: the high word of a
    -- number that fits into one.
    if let some g' ← absent g h terms c then
      let some g' := g' | return none
      g := g'
      continue
    let free := terms.filter fun (v,k) => k.natAbs = 1 && opaque? v &&
      products.any (fun e => e != v && (e.find? (· == v)).isSome) && !terms.any fun (e,_) => e != v && (e.find? (· == v)).isSome
    let free := free.filter fun (v,_) => age v > 0
    let some first := free[0]? | continue
    let (v,k) := free.foldl (fun m x => if age m.1 < age x.1 then x else m) first
    if (← get).defs.contains v then continue
    -- `k*v + rest = 0`
    let side (positive : Bool) : Option Expr := Id.run do
      let mut out := none
      let add (out : Option Expr) (e : Expr) := some (out.elim e (mkNatAdd · e))
      for (e,n) in terms do
        let n := -k*n
        if e != v && decide (0 < n) == positive then
          out := add out (if n.natAbs = 1 then e else mkNatMul (L n.natAbs) e)
      let c := -k*c
      if c != 0 && decide (0 < c) == positive then out := add out (L c.natAbs)
      return out
    let value := match side true, side false with
      | some p, some n => mkNatSub p n
      | some p, none => p
      | none, _ => L 0
    -- With what is known already the value may lead back to the unknown. The value of an equation before this one
    -- is a fact of the new goal only.
    if ← g.withContext (circular v value) then continue
    let atoms := linearAtoms p
    let near := (facts.zip props).filter fun (_,q) => (linearAtoms q).any atoms.contains
    let known := near.toList.map (·.1)
    if let some h ← g.withContext <| omega? (if known.contains h then known else h :: known) (mkNatEq v value) then
      let some g' ← learn g (mkNatEq v value) h | return none
      g := g'
  return some g

/-- Normalizes the definitions of some variables again. A bound that was learned after a definition
removes wraps and high words from it, and what uses the variable then sees the short form. A wrap that
goes away leaves a bound behind, which the high word of the same number needs: hence a second pass. -/
def renew (used : Expr → Bool) : M Unit := do
  for _ in [0:2] do
    let mut changed := false
    for i in [0:(← get).eqs.size] do
      let (v,t,pf) := (← get).eqs[i]!
      unless used v do continue
      if (heads (fun e => (bin? e ``HMod.hMod).isSome || (bin? e ``HDiv.hDiv).isSome) t).isEmpty then continue
      let r ← normalize t
      if r.expr != t then
        trace[core.arith] "definition of {v} again: {r.expr}"
        changed := true
        let pf ← mkEqTrans pf (← r.getProof)
        modify fun s => {s with eqs := s.eqs.set! i (v,r.expr,pf), defs := s.defs.insert v (r.expr,pf)}
    unless changed do return

/-- Whether a comparison in `p` has an answer by now, from bounds and stated facts alone. -/
partial def answered (p : Expr) : M Bool := do
  if (← get).truths.contains p then return true
  let next (e : Expr) : Expr := match lit? e with | some n => L (n+1) | none => mkNatAdd e (L 1)
  let le (a b : Expr) : M Bool := return (← quickLe a b).isSome
  match p with
  | .app (.const ``Not _) a => answered a
  | .app (.app (.const ``And _) a) b | .app (.app (.const ``Or _) a) b => answered a <||> answered b
  | .forallE _ a b _ => if b.hasLooseBVars then return false else answered a <||> answered b
  | _ =>
    if let some (a,b) := eq? p then return ← le (next a) b <||> le (next b) a <||> (le a b <&&> le b a)
    if let some (a,b) := rel? p ``LT.lt then return ← le (next a) b <||> le b a
    if let some (a,b) := rel? p ``LE.le then return ← le a b <||> le (next b) a
    return false

/-- Normalizes facts again while the table still removes wraps. -/
partial def settle (g : MVarId) (fuel : Nat := 3) : M (Option MVarId) := g.withContext do
  Verify.stage "rebuild" rebuild
  Verify.stage "renewed" renewed
  if fuel = 0 then return some g
  let some g ← Verify.stage "express" <| express g | return none
  g.withContext do
  let facts := (← get).facts
  let mut g := g
  let mut changed := false
  -- Definitions are read through the goal only: the facts have them substituted already.
  let goal ← instantiateMVars (← g.getType)
  for i in [0:(← get).eqs.size] do
    let (v,t,pf) := (← get).eqs[i]!
    let {named,shares,..} ← get
    -- a definition that has a name's quotient written out is given out like that, whether the goal mentions it or not
    let late := shares && !(heads (nameable named) t).isEmpty
    unless late || (goal.find? (· == v)).isSome do continue
    unless !late && (heads (fun e => (bin? e ``HMod.hMod).isSome) t).isEmpty do
      let r ← normalize t
      if r.expr != t then
        changed := true
        let pf ← mkEqTrans pf (← r.getProof)
        modify fun s => {s with eqs := s.eqs.set! i (v,r.expr,pf), defs := s.defs.insert v (r.expr,pf)}
  for f in facts do
    let p ← inferType f
    let {defs,named,names,shares,..} ← get
    let names := names || shares
    -- a choice that got its name after this fact, except in the fact that gives the name
    let names := names && (eq? p).all fun (_,t) => !named.contains t
    let mut stale := !(heads (fun e => (bin? e ``HMod.hMod).isSome || defs.contains e || names && nameable named e) p).isEmpty
    -- A later fact can have decided the condition of an implication, and then the other half holds. Most are as open as
    -- before, so this asks only for what is known without a search.
    if let .forallE _ a b _ := p then
      unless stale || b.hasLooseBVars do stale ← g.withContext <| answered a <||> answered b
    if stale then
      let (r,notes) ← g.withContext <| Verify.stageOf (return m!"settle {← Verify.brief p}") <| readAgain f p
      if r.expr != p then
        changed := true
        let some g' ← replaceFact g f r notes | return none
        g := g'
  if changed then settle g (fuel-1) else return some g

/-- Normalizes the facts that contain a condition or a choice, after a case distinction, and those about an unknown
that has one value left in this case. A word that kept its name because its value was a choice has the value now, and
a choice can have got a shorter form after a fact that has it. What mentions such a word or such a choice is read
again. -/
def refresh (g : MVarId) : M (Option MVarId) := g.withContext do
  rebuild
  let mut g := g
  let fixed := (← get).defs.fold (init := ({} : VarSet)) fun m x (t,_) =>
    match x with | .fvar v => if (lit? t).isSome then m.insert v else m | _ => m
  -- not the bounds that fix it
  let about (p : Expr) := !fixed.isEmpty && (p.find? fun e =>
    e.isApp && e.getAppNumArgs == 6 && e.getAppArgs.any fun a => a.isFVar && fixed.contains a.fvarId!).isSome
  let choices (p : Expr) : M Bool := return (condition? p).isSome || p.isAppOfArity ``Or 2 || about p
  let words (p : Expr) : M Bool := do
    let {defs,named,names,shares,..} ← get
    let names := names || shares
    let old (e : Expr) : Bool := (e.find? fun e => e.isFVar && defs.contains e || names && nameable named e).isSome
    return match eq? p with
      | some (v,t) => if names && named.contains t then false else if defs.contains v then old t else old p
      | none => old p
  for stale in [choices,words] do
    for f in (← get).facts do
      let p ← g.withContext <| inferType f
      if ← stale p then
        let (r,notes) ← g.withContext <| Verify.stageOf (return m!"refresh {← Verify.brief p}") <| readAgain f p
        if r.expr != p then
          let some g' ← replaceFact g f r notes | return none
          g := g'
  -- a definition does not replace an older one
  g.withContext rebuild
  return some g

/-! ### Goals -/

/-- What remains of a goal, and the facts at that point. -/
structure Open where
  goal : MVarId
  reason : String

/-- Closes a goal without case distinctions on its shape. The goal is a fact by contradiction. -/
def contradiction (g : MVarId) (level : Nat) : M Bool := g.withContext do
  let mut facts ← useful
  let some p ← omega? facts.toList (mkConst ``False) | do
    if let some same ← alike facts then
      if let some p ← omega? same.toList (mkConst ``False) then
        g.assign (← mkFalseElim (← g.getType) p)
        return true
      facts := same
    if level = 0 then return false
    if level = 1 then
      let more ← byWords
      unless more.isEmpty do
        trace[core.arith] "by words: {← (facts ++ more).mapM fun e => (inferType e : MetaM Expr)}"
        if let some p ← Verify.stage "words" <| refute (facts ++ more) then
          g.assign (← mkFalseElim (← g.getType) p)
          return true
    for l in [1:level+1] do
      let more ← consequences l
      trace[core.arith] "level {l}: {← (facts ++ more).mapM fun e => (inferType e : MetaM Expr)}"
      if let some p ← refute (facts ++ more) then
        g.assign (← mkFalseElim (← g.getType) p)
        return true
    return false
  g.assign (← mkFalseElim (← g.getType) p)
  return true

theorem optimum_max {P Q : Nat → Prop} {x : Nat} (h : Math.IsMax P x) (e : ∀ z, P z ↔ Q z) :
    Math.IsMax Q x := ⟨(e x).mp h.1,fun z q => h.2 z ((e z).mpr q)⟩
theorem optimum_min {P Q : Nat → Prop} {x : Nat} (h : Math.IsMin P x) (e : ∀ z, P z ↔ Q z) :
    Math.IsMin Q x := ⟨(e x).mp h.1,fun z q => h.2 z ((e z).mpr q)⟩
theorem same_max {P : Nat → Prop} {x y : Nat} (h : Math.IsMax P x) (g : Math.IsMax P y) : y = x := g.unique h
theorem same_max' {P : Nat → Prop} {x y : Nat} (h : Math.IsMax P x) (g : Math.IsMax P y) : x = y := h.unique g
theorem same_min {P : Nat → Prop} {x y : Nat} (h : Math.IsMin P x) (g : Math.IsMin P y) : y = x := g.unique h
theorem same_min' {P : Nat → Prop} {x y : Nat} (h : Math.IsMin P x) (g : Math.IsMin P y) : x = y := h.unique g


/-- Applies a rule whose first premise is the given proof. The other premises remain. -/
def applyTo (g : MVarId) (rule : Name) (h : Expr) : MetaM (Option (List MVarId)) := g.withContext do
  let i :: rest ← g.apply (mkConst rule) | return none
  unless ← isDefEq (.mvar i) h do return none
  return some (← rest.filterM fun m => return !(← m.isAssigned))

/-- `L ≤ (x - x*u/t) * (y - y*v/t)`: the rests after two rounded shares of the same whole. -/
private def shares? (a b : Expr) : M (Option Expr) := do
  let some (X,Y) := bin? b ``HMul.hMul | return none
  let rest (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr)) := do
    let some (x,q) := bin? e ``HSub.hSub | return none
    let some (n,t) := bin? q ``HDiv.hDiv | return none
    let some (u,v) := bin? n ``HMul.hMul | return none
    let other := if u == x then some v else if v == x then some u else none
    let some w := other | return none
    let some h ← Mono.equal? n (mkNatMul x w) | return none
    return some (x,n,t,w,h)
  let some (x,n,t,u,e) ← rest X | return none
  let some (y,m,t',v,f) ← rest Y | return none
  unless t == t' do return none
  let some pos ← linear (mkNatLT (mkNatLit 0) t) | return none
  let goal := mkNatLE (mkNatMul a (mkNatMul t t)) (mkNatMul (mkNatMul x (mkNatSub t u)) (mkNatMul y (mkNatSub t v)))
  let some (l,r) := rel? goal ``LE.le | return none
  let some h ← proveLe l r | return none
  return some (mkAppN (mkConst ``rests_of_shares) #[x,y,n,m,t,u,v,a,e,f,pos,h])

/-- The condition of a case split among the facts that is closest to the goal. A variable of the goal
has distance 0, and one more with each fact between them. Of equals the latest counts: a path tells
what it computed for this goal last. A choice that has a name stands two further away: with its name it can be read
in either case, and a choice inside of another term cannot. -/
private def nearest (t : Expr) : M (Option Expr) := do
  let vars (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds
  let mut far : VarMap Nat := {}
  let mut rows := #[]
  let mut found := #[]
  -- the conditions that only choices with a name have
  let mut own : Array Expr := #[]
  let {names,..} ← get
  for f in (← get).facts do
    let p ← instantiateMVars (← inferType f)
    rows := rows.push (vars p)
    if let some c := condition? p then
      if names then
        if (eq? p).any fun (v,t) => v.isFVar && isChoice t then
          unless found.any (·.1 == c) do own := own.push c
        else own := own.erase c
      found := found.push (c,vars c)
  if found.size ≤ 1 then return found[0]?.map (·.1)
  for v in vars t do far := far.insert v 0
  for d in [1:4] do
    let mut next := far
    for r in rows do
      if r.any far.contains then
        for v in r do next := next.insertIfNew v d
    far := next
  let score (vs : Array FVarId) : Nat := vs.foldl (fun m v => max m (far.getD v 9)) 0
  let mut best := none
  for (c,vs) in found do
    let k := if names && own.contains c then score vs + 2 else score vs
    if best.all fun (_,l) => k ≤ l then best := some (c,k)
  return best.map (·.1)

/-- A proof of `a = b` if both sides are equal after expansion. -/
def expanded (t : Expr) : M (Option Expr) := do
  if (eq? t).isNone then return none
  for apart in [false,true] do
    let r ← canonical t apart
    if let some (a,b) := eq? r.expr then
      if a == b then
        let eq ← mkEqRefl a
        return some (← match r.proof? with | some p => mkEqMPR p eq | none => pure eq)
  return none

/-- What `e = 0` makes zero: the terms of a sum, without their constant factors. -/
private partial def vanishing (e : Expr) : Array Expr :=
  if let some (a,b) := bin? e ``HAdd.hAdd then vanishing a ++ vanishing b
  else match bin? e ``HMul.hMul with
    | some (a,b) => if (lit? a).any (0 < ·) then vanishing b else if (lit? b).any (0 < ·) then vanishing a else #[]
    | none => if (lit? e).isSome then #[] else #[e]

/-- Whether `p` says that one of several numbers is zero, each with the property `ok`. -/
private partial def zeros (p : Expr) (ok : Expr → Bool := fun _ => true) : Bool :=
  match p with
  | .app (.app (.const ``Or _) a) b => zeros a ok && zeros b ok
  | _ => match eq? p with
    | some (e,zero) => lit? zero == some 0 && ok e
    | none => false

/-- One of several numbers is zero, and `t` has an unknown less in every case. -/
private def someZero (p t : Expr) : Bool := zeros p fun e => (vanishing e).any (·.occurs t)

/-- Reads the facts about loops again. Each was read when some of the equations were not known yet, and the number that
a loop has found is recognised by its form: `x + 0*2^256` is not the word `y` that the goal has for it. -/
private def renewLoops : M Unit := do
  for i in [0:(← get).raw.size] do
    let (p,h) := (← get).raw[i]!
    let r ← normalize p
    if r.expr != p then
      let h ← r.mkCast h
      modify fun s => {s with raw := s.raw.set! i (r.expr,h)}

mutual
/-- Closes the goal, or returns the first part that stays open. -/
partial def solve (g : MVarId) (splits : Nat) : M (Option Open) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let r ← Verify.stage "goal" <| normalize t
  let g ← applySimpResultToTarget g t r
  let t := r.expr
  match t with
  | .const ``True _ => g.assign (mkConst ``True.intro); return none
  | .app (.app (.const ``And _) _) _ =>
    let [a,b] ← g.apply (mkConst ``And.intro) | return some ⟨g,"and"⟩
    let s ← get
    if let some o ← solve a splits then return some o
    set s
    solve b splits
  | .app (.app (.const ``Iff _) p) q =>
    if let some (h,open_) ← Balance.matching? p q then
      let s ← get
      if ← quickly (open_.allM fun k => do set s; return (← solve k.mvarId! splits).isNone) then g.assign h; return none
    if ← falsified t then return some ⟨g,falsifiedReason⟩
    if ← quickly (contradictionOf g 0) then return none
    let [a,b] ← g.apply (mkConst ``Iff.intro) | return some ⟨g,"iff"⟩
    let s ← get
    if let some o ← solve a splits then return some o
    set s
    solve b splits
  | .forallE .. =>
    let (h,g) ← g.intro1P
    g.withContext do
      let p ← h.getType
      if ← isProp p then
        restrict (← instantiateMVars p)
        let some g ← learn g p (.fvar h) | return none
        let some g ← settle g 1 | return none
        solve g splits
      else
        extend (.fvar h)
        solve g splits
  | .app (.const ``Not _) p =>
    let g ← g.replaceTargetDefEq (.forallE `h p (mkConst ``False) .default)
    solve g splits
  | .app (.app (.const ``Math.IsMax _) P) x => optimum g true P x splits
  | .app (.app (.const ``Math.IsMin _) P) x => optimum g false P x splits
  | _ =>
    -- An equation between other things, such as two messages, has no proof from numbers. What is left is that the
    -- facts contradict each other, and more rules look for that if the goal says so.
    if let some (type,_,_) := t.eq? then
      unless type.isConstOf ``Nat || type.isProp do
        if ← g.assumptionCore then return none
        return ← solve (← g.exfalso) splits
    if let some (max,P) := Optima.exists? t then
      if ← quickly (Optima.found g max P fun g => quickly (return (← solve g splits).isNone)) then return none
    close g t splits

partial def quickly (k : M Bool) : M Bool := do
  let s ← get
  let saved ← (saveState : MetaM _)
  let ok ← try k catch e => trace[core.arith] "failed: {e.toMessageData}"; pure false
  unless ok do saved.restore
  set s
  return ok

partial def contradictionOf (g : MVarId) (level : Nat) (focus := false) : M Bool := g.withContext do
  let t ← g.getType
  if focus then
    let vs := (collectFVars {} (← instantiateMVars t)).fvarIds.foldl (·.insert ·) ({} : VarSet)
    -- Nothing is left out: the general attempt does the same.
    let all := (← useful).size
    modify ({· with focus := some vs})
    if (← useful).size = all then return false
  if t.isConstOf ``False then contradiction g level else
  let not := mkNot t
  let m ← mkFreshExprMVar (some (Expr.forallE `h not (mkConst ``False) .default))
  g.assign (mkApp2 (mkConst ``Classical.byContradiction) t m)
  let (h,g1) ← m.mvarId!.intro1P
  g1.withContext <| restrict not
  let some g2 ← g1.withContext <| learn g1 not (.fvar h) | return true
  g2.withContext do
    rebuild
    contradiction g2 level

/-- The number after the greatest one with the property does not have it. Several bounds together have no closed form,
so this is tried where the goal is false: then all of them hold for the next number. -/
partial def beyond (g : MVarId) (t : Expr) : M Bool := g.withContext do
  for (max,P,y,h) in (← get).optima do
    let p := P.beta #[if max then mkNatAdd y (L 1) else mkNatSub y (L 1)]
    unless p.isAppOfArity ``And 2 do continue
    let p := if max then p else mkAnd (mkNatLT (L 0) y) p
    let m ← mkFreshExprSyntheticOpaqueMVar (.forallE `h (mkNot t) p .default)
    let ok ← quickly do
      let (no,g) ← m.mvarId!.intro1P
      g.withContext do
        restrict (mkNot t)
        let some g ← (if t.isConstOf ``False then pure (some g) else learn g (mkNot t) (.fvar no)) | return true
        let some g ← refresh g | return true
        let mut rest := [g]
        let s ← get
        while !rest.isEmpty do
          let g :: more := rest | break
          rest := more
          if (← instantiateMVars (← g.getType)).isAppOfArity ``And 2 then rest := (← g.apply (mkConst ``And.intro)) ++ rest else
            set s
            unless ← contradictionOf g 0 do return false
        return true
    if ok then
      g.assign (mkAppN (mkConst (if max then ``Optima.max_next else ``Optima.min_next)) #[P,y,t,h,← instantiateMVars m])
      return true
  return false

/-- Every case of the disjunction `p`. -/
partial def alternatives (g : MVarId) (p h : Expr) (splits : Nat) : M (Option Open) := g.withContext do
  if let .app (.app (.const ``Or _) a) b := p then
    let t ← g.getType
    let left ← mkFreshExprSyntheticOpaqueMVar (.forallE `h a t .default)
    let right ← mkFreshExprSyntheticOpaqueMVar (.forallE `h b t .default)
    g.assign (mkAppN (mkConst ``Or.elim) #[a,b,t,h,left,right])
    let s ← get
    for (q,m) in [(a,left),(b,right)] do
      set s
      let (h,g) ← m.mvarId!.intro1P
      if let some o ← alternatives g q (.fvar h) splits then return some o
    return none
  restrict p
  let some g ← learn g p h | return none
  let some g ← refresh g | return none
  solve g splits

/-- Optima: a known optimum of an equivalent condition, or the definition. -/
partial def optimum (g : MVarId) (max : Bool) (P x : Expr) (splits : Nat) : M (Option Open) := g.withContext do
  renewLoops
  -- A bound that is itself a solution is the greatest one.
  for (p,h) in (← get).raw do
    let_expr Math.Top Q y := p | continue
    let known := (← get).optima.any fun (_,Q',y',_) => Q' == Q && y' == y
    let fits := if max then y == x else mkNatAdd y (L 1) == x
    if fits && !known then
      let q ← mkFreshExprSyntheticOpaqueMVar (Q.beta #[y])
      -- its condition can depend on the same cases as the goal
      if ← Verify.stage "optimum: a bound that fits" <| quickly (return (← solve q.mvarId! (Nat.max 1 splits)).isNone) then
        let m ← mkAppM ``Math.Top.max #[h,← instantiateMVars q]
        if max then modify fun s => {s with normal := {}, fruitless := {}, optima := s.optima.push (true,Q,y,m)}
        else
          let ok ← quickly do
            let some gs ← applyTo g ``Math.Newton.least_of m | return false
            for g in gs do
              unless (← solve g (Nat.max 1 splits)).isNone do return false
            return true
          if ok then return none
  for (max',Q,y,h) in (← get).optima do
    if max' == max && y == x then
      if Q == P then g.assign h; return none
      let ok ← Verify.stage "optimum: the same condition" <| quickly do
        let some [e] ← applyTo g (if max then ``optimum_max else ``optimum_min) h | return false
        return (← solve e 0).isNone
      if ok then return none
  -- the end of a search for the last number that satisfies a test
  let searches := (← get).raw.filter (·.1.isAppOfArity ``Math.Halving.Inv 4)
  -- The search that found `x` comes first. With another one everything would be multiplied out before its number turns out
  -- to be the wrong one.
  let own ← searches.mapM fun (p,_) => return (← Mono.equal? x (if max then p.getArg! 2 else mkNatAdd (p.getArg! 2) (L 1))).isSome
  let order := (searches.zip own).filter (·.2) ++ (searches.zip own).filter (!·.2)
  for ((p,h),_) in order do
    let s ← get
    let ok ← Verify.stage "optimum: the end of a search" <| quickly do
      let done ← mkFreshExprSyntheticOpaqueMVar (mkNatEq (mkNatSub (p.getArg! 3) (p.getArg! 2)) (L 1))
      unless (← solve done.mvarId! 0).isNone do return false
      let some gs ← Slope.exit? g max p h (← instantiateMVars done) | return false
      gs.allM fun g => do set s; return (← solve g 0).isNone
    if ok then return none
    set s
  let [a,b] ← g.apply (mkConst ``And.intro) | return some ⟨g,"optimum"⟩
  let s ← get
  let a ← a.replaceTargetDefEq (P.beta #[x])
  if let some o ← Verify.stage "optimum: holds" <| solve a splits then return some o
  set s
  let z := .bvar 0
  let b ← b.replaceTargetDefEq (.forallE `z (mkConst ``Nat)
    (.forallE `h (P.beta #[z]) (if max then mkNatLE (.bvar 1) x else mkNatLE x (.bvar 1)) .default) .default)
  Verify.stage "optimum: no better one" <| solve b splits

/-- `a ≤ b` if the facts put a power with the exponent `a` below one with an exponent of at most `b+1`. -/
partial def exponents (g : MVarId) (a b : Expr) : M Bool := do
  let mut powers : Array (Nat × Expr) := #[]
  for f in (← get).facts do
    -- a power can also stand in one case of a fact
    for e in (heads (fun e => (bin? e ``HPow.hPow).isSome) (← instantiateMVars (← inferType f))).toArray do
      let some (k,n) := bin? e ``HPow.hPow | continue
      if let some k := lit? k then
        if 1 < k && !powers.contains (k,n) then powers := powers.push (k,n)
  for (k,n) in powers do
    unless n == a do continue
    let small ← mkDecideProof (mkNatLT (mkNatLit 1) (mkNatLit k))
    -- `1+b` in this order: the normal form of the power is then `k * k^b`
    for e in #[mkNatAdd (mkNatLit 1) b] ++ (powers.filter fun (k',n') => k' == k && n' != a).map (·.2) do
      let le ← mkFreshExprSyntheticOpaqueMVar (mkNatLE e (mkNatAdd b (mkNatLit 1)))
      let lt ← mkFreshExprSyntheticOpaqueMVar
        (.forallE `h (mkNatLT b a)
          (mkNatLT (← mkAppM ``HPow.hPow #[mkNatLit k,a]) (← mkAppM ``HPow.hPow #[mkNatLit k,e])) .default)
      let ok ← quickly do
        let s ← get
        unless (← solve le.mvarId! 0).isNone do return false
        set s
        return (← solve lt.mvarId! 0).isNone
      if ok then
        g.assign (mkAppN (mkConst ``Math.Power.exponent_le)
          #[mkNatLit k,a,b,e,small,← instantiateMVars lt,← instantiateMVars le])
        return true
  return false

/-- A goal without logical structure to follow. -/
partial def close (g : MVarId) (t : Expr) (splits : Nat) : M (Option Open) := g.withContext do
  trace[core.arith] "goal, {splits} splits: {t}"
  if let some (a,b) := rel? t ``LE.le then
    if let some p ← quickLe a b then g.assign p; return none
    if let some p ← partsLe a b then g.assign p; return none
    if let some p ← known? a b then g.assign p; return none
  if let some (a,b) := rel? t ``LT.lt then
    if let some p ← known? (mkNatAdd a (L 1)) b then g.assign (← mkExpectedTypeHint p t); return none
  if let some (t',h) ← aligned t then
    let g' ← mkFreshExprSyntheticOpaqueMVar t'
    g.assign (← mkEqMPR h g')
    -- The normal form of the goal could undo this, and then it would never end.
    return ← close g'.mvarId! t' splits
  if let some r ← Verify.stageOf (do return m!"expand {← Verify.brief t}") <| expanded t then g.assign r; return none
  -- `x % m = x` says no more and no less than `x < m`, and a bound has the whole search
  if let some (a,b) := eq? t then
    for (a,b,rule) in [(a,b,``whole_rest),(b,a,``whole_rest')] do
      let some (x,m) := bin? a ``HMod.hMod | continue
      let some same ← expanded (mkNatEq x b) | continue
      let small ← mkFreshExprSyntheticOpaqueMVar (mkNatLT x m)
      g.assign (mkAppN (mkConst rule) #[x,m,b,same,small])
      return ← solve small.mvarId! splits
  if let some (t',h) ← opposite? t then
    let g' ← mkFreshExprSyntheticOpaqueMVar t'
    g.assign (← mkEqMPR h g')
    return ← close g'.mvarId! t' splits
  if let some r ← byFactor t then g.assign r; return none
  if ← Verify.stage "falsify" <| falsified t then return some ⟨g,falsifiedReason⟩
  let known ← returnsIn t
  unless known.isEmpty do if let some p ← linear t known then g.assign p; return none
  if let some (a,b) := rel? t ``LE.le then
    if let some p ← sumsLe? a b then g.assign p; return none
    if let some (k,x,y) ← commonFactor? a b then
      if let some h ← proveLe x y then
        if let (some ea,some eb) := (← Mono.equal? a (mkNatMul k x),← Mono.equal? b (mkNatMul k y)) then
          g.assign (mkAppN (mkConst ``common_factor) #[a,b,k,x,y,ea,eb,h]); return none
    if let some p ← shares? a b then g.assign p; return none
    if let some p ← termwise? a b then g.assign p; return none
    if let some p ← termwiseBy? a b then g.assign p; return none
  if let some (a,b) := rel? t ``LT.lt then
    if let some p ← termwise? (mkNatAdd a (L 1)) b then g.assign (← mkExpectedTypeHint p t); return none
  if ← Verify.stage "linear" <| quickly (contradictionOf g 0) then return none
  -- The solver has products as unknowns and does not see that one with a factor zero vanishes. What was learned
  -- after such a fact can leave a single case of it.
  for f in (← get).facts do
    let p ← instantiateMVars (← inferType f)
    unless p.isAppOfArity ``Or 2 && zeros p do continue
    let r ← withoutFact f <| normalize p
    if r.expr.isAppOfArity ``Or 2 && !someZero r.expr t then continue
    modify fun s => {s with facts := s.facts.filter (· != f)}
    return ← alternatives g r.expr (← r.mkCast f) splits
  if let some (a,b) := rel? t ``LE.le then
    if ← quickly (exponents g a b) then return none
  if let some (a,b) := eq? t then
    if lit? b == some 0 then
      let ok ← quickly do
        let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLE a b)
        unless ← exponents m.mvarId! a b do return false
        g.assign (mkApp2 (mkConst ``Nat.eq_zero_of_le_zero) a (← instantiateMVars m))
        return true
      if ok then return none
  if splits > 0 || 0 < (← get).decisions then
    if let some p ← Verify.stage "nearest" (match condition? t with | some p => pure (some p) | none => nearest t) then
      if Verify.hence.core.steps.get (← getOptions) then Verify.say m!"  cases of {← Verify.brief p}"
      if 0 < (← get).decisions then
        if let some (q,h) ← Verify.stage "decided" <| decided? p then
          modify fun s => {s with decisions := s.decisions-1}
          let some g ← learn g q h | return none
          let some g ← refresh g | return none
          return ← solve g splits
      if splits > 0 then
        let d := mkApp (mkConst ``Classical.propDecidable) p
        let yes ← mkFreshExprSyntheticOpaqueMVar (.forallE `h p t .default)
        let no ← mkFreshExprSyntheticOpaqueMVar (.forallE `h (mkNot p) t .default)
        g.assign (← mkAppOptM ``dite #[t,p,d,yes,no])
        let s ← get
        for side in [yes,no] do
          set s
          let (h,g) ← side.mvarId!.intro1P
          let o ← g.withContext do
            restrict (← instantiateMVars (← h.getType))
            let some g ← learn g (← h.getType) (.fvar h) | return none
            let some g ← refresh g | return none
            solve g (splits-1)
          if o.isSome then return o
        return none
  if let some (a,b) := eq? t then
    for op in [``HDiv.hDiv,``HMod.hMod] do
      if let (some (x,y),some (u,v)) := (bin? a op,bin? b op) then
        let ok ← quickly do
          if x == u && y == v then return false
          let rule := if op == ``HDiv.hDiv then ``same_div else ``same_mod
          let [a,b] ← g.apply (mkConst rule) | return false
          let s ← get
          unless (← solve a 0).isNone do return false
          set s
          return (← solve b 0).isNone
        if ok then return none
    for (max,_,y,h) in (← get).optima do
      for side in [b,a] do
        if y == side then
          let name := match max, side == b with
            | true, true => ``same_max | true, false => ``same_max'
            | false, true => ``same_min | false, false => ``same_min'
          let ok ← quickly do
            let some [e] ← applyTo g name h | return false
            return (← solve e 0).isNone
          if ok then return none
  if ← quickly (Optima.compare g t fun g => quickly (return (← solve g 0).isNone)) then return none
  if ← Verify.stage "the next number" <| beyond g t then return none
  if ← payout g t fun g => quickly (return (← solve g 0).isNone) then return none
  for (a,b,p) in ← Optima.passed normalize do
    if (← quickLe a b).isNone then
      modify fun s => {s with normal := {}, fruitless := {}, facts := s.facts.push (mkExpectedPropHint p (mkNatLE a b))}
      order a b p
  -- The facts that fix a quotient are products with its divisor. Only an inequality can be multiplied by it, and the
  -- negation of an equation is none. Below zero there is only zero: the normal form of `a ≤ 0` is `a = 0` again, and
  -- this would never end.
  if let some (a,b) := eq? t then
    if !(lit? a == some 0 || lit? b == some 0) && (t.find? fun e => (bin? e ``HDiv.hDiv).any (lit? ·.2 |>.isNone)).isSome then
      let ok ← Verify.stage "two inequalities" <| quickly do
        let below ← mkFreshExprSyntheticOpaqueMVar (mkNatLE a b)
        let above ← mkFreshExprSyntheticOpaqueMVar (mkNatLE b a)
        g.assign (mkAppN (mkConst ``Nat.le_antisymm) #[a,b,below,above])
        let s ← get
        unless (← solve below.mvarId! 0).isNone do return false
        set s
        return (← solve above.mvarId! 0).isNone
      if ok then return none
  if let some p ← Verify.stage "quotient of the goal" <| byQuotient t then g.assign p; return none
  orderDifferences t
  for (level,focus) in [(1,true),(2,true),(1,false),(2,false),(3,false)] do
    if ← Verify.stageOf (pure m!"products {level}, {focus}") <| quickly (contradictionOf g level focus) then return none
  if let some (a,b) := rel? t ``LE.le then
    if let some p ← Verify.stage "through a third fraction" <| throughMiddle a b then g.assign p; return none
  if ← stocks g t fun g => quickly (return (← solve g 0).isNone) then return none
  if ← coveredPayout g t fun g => quickly (return (← solve g 0).isNone) then return none
  return some ⟨g,"no rule applies"⟩
end

end Hence.Core.Tactic
