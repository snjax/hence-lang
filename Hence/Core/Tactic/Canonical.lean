import Hence.Core.Tactic.Arith
import Hence.Core.Tactic.Monomial

/-! Sums of monomials for expressions. The order of the atoms is part of the state, so equal
polynomials always get the same form. -/
namespace Hence.Core.Tactic
open Lean Meta

private def L (n : Nat) : Expr := mkNatLit n

namespace Mono

def E.quote : E → Expr
  | .num n => mkApp (mkConst ``E.num) (mkRawNatLit n)
  | .atom i => mkApp (mkConst ``E.atom) (mkRawNatLit i)
  | .add a b => mkApp2 (mkConst ``E.add) a.quote b.quote
  | .mul a b => mkApp2 (mkConst ``E.mul) a.quote b.quote
  | .pow a n => mkApp2 (mkConst ``E.pow) a.quote (mkRawNatLit n)

private def listOf (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) t a r) (mkApp (mkConst ``List.nil [0]) t)

def quoteP (p : P) : Expr :=
  let nat := mkConst ``Nat
  let line := mkApp (mkConst ``List [0]) nat
  listOf (mkApp2 (mkConst ``Prod [0,0]) nat line) (p.map fun (c,l) =>
    mkApp4 (mkConst ``Prod.mk [0,0]) nat line (mkRawNatLit c) (listOf nat (l.map mkRawNatLit)))

abbrev R := StateT (Array Expr) MetaM

def index (e : Expr) : R Nat := do
  match (← get).findIdx? (· == e) with
  | some i => return i
  | none => modify (·.push e); return (← get).size-1

partial def reify (e : Expr) : R E := do
  if let some n := lit? e then return .num n
  if let some (a,b) := bin? e ``HAdd.hAdd then return .add (← reify a) (← reify b)
  if let some (a,b) := bin? e ``HMul.hMul then return .mul (← reify a) (← reify b)
  if let some (a,n) := bin? e ``HPow.hPow then
    if let some n := lit? n then if n ≤ 16 then return .pow (← reify a) n
  return .atom (← index e)

def monomial (as : Array Expr) (l : List Nat) : Expr :=
  match l.reverse with
  | [] => L 1
  | i :: r => r.foldl (fun acc j => mkNatMul as[j]! acc) as[i]!

def build (as : Array Expr) : P → Expr
  | [] => L 0
  | p => match (p.map one).reverse with
    | [] => L 0
    | t :: r => r.foldl (fun acc u => mkNatAdd u acc) t
where one : Nat × List Nat → Expr
  | (c,[]) => L c
  | (c,l) => if c = 1 then monomial as l else mkNatMul (L c) (monomial as l)

def quoteAtoms (as : Array Expr) : Expr := listOf (mkConst ``Nat) as.toList

/-- `pf as : type`, checked for variables in place of the atoms. With the atoms themselves the
kernel evaluates them when it compares the sums, and a term like `(x + (2^256-1)) % 2^256 / 4`
is then unrolled one by one. Only the atoms of `type` stand in the proof. The table is shared, and it
can have others from a condition that was read under a variable which no longer exists. -/
def overAtoms (as : Array Expr) (type : Expr) (pf : Expr → Expr) : MetaM Expr := do
  -- The list belongs to many statements, and this one is about a few of its atoms.
  let found ← IO.mkRef (Array.replicate as.size false)
  type.forEach' fun e => do
    let some i := as.findIdx? (· == e) | return true
    found.modify (·.set! i true)
    return false
  let found ← found.get
  let own := (Array.range as.size).filter (found[·]!)
  let decls := own.map fun _ => (`x,fun _ => pure (mkConst ``Nat))
  let general ← withLocalDeclsD decls fun xs => do
    let names := (own.zip xs).foldl (init := Array.replicate as.size (L 0)) fun names (i,x) => names.set! i x
    let type := type.replace fun e => (as.findIdx? (· == e)).map (names[·]!)
    mkLambdaFVars xs (← mkExpectedTypeHint (pf (quoteAtoms names)) type)
  return mkAppN general (own.map (as[·]!))

/-- The sum of monomials equal to `e`, with a proof. The atoms are shared between calls. -/
def expand? (e : Expr) : R (Option (P × Expr × Expr)) := do
  let r ← reify e
  let p := r.norm
  if p.length > 200 then return none
  let as ← get
  let e' := build as p
  if e' == e then return none
  let pf := fun atoms => mkAppN (mkConst ``Mono.expand) #[atoms,r.quote,quoteP p,
    mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr P) (quoteP p)]
  return some (p,e',← overAtoms as (mkNatEq e e') pf)
where
  toTypeExpr (_ : Type) : Expr :=
    mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat)
      (mkApp (mkConst ``List [0]) (mkConst ``Nat)))

/-- A proof of `a = b` for equal polynomials. -/
def equal? (a b : Expr) : MetaM (Option Expr) := do
  let ((x,y),as) ← (do return (← reify a,← reify b) : R (E × E)).run #[]
  let p := x.norm
  unless p == y.norm do return none
  let pf := fun atoms => mkAppN (mkConst ``Mono.same) #[atoms,x.quote,y.quote,
    mkApp2 (mkConst ``Eq.refl [1]) (expand?.toTypeExpr P) (quoteP p)]
  return some (← overAtoms as (mkNatEq a b) pf)

/-- `a-b` for polynomials, when `b` is a part of `a`. -/
def minus? (a b : Expr) : MetaM (Option Expr) := do
  let ((x,y),as) ← (do return (← reify a,← reify b) : R (E × E)).run #[]
  let mut p := x.norm
  let q := y.norm
  if q.isEmpty then return none
  for (c,l) in q do
    let some (d,_) := p.find? (·.2 == l) | return none
    if d < c then return none
    p := p.filterMap fun t => if t.2 == l then (if d = c then none else some (d-c,l)) else some t
  return some (build as p)

/-- Replaces the atom `a` of a polynomial. -/
partial def swap (a b e : Expr) : Expr :=
  if e == a then b else
  match e with
  | .app (.app f x) y =>
    if (bin? e ``HAdd.hAdd).isSome || (bin? e ``HMul.hMul).isSome then mkApp2 f (swap a b x) (swap a b y)
    else if (bin? e ``HPow.hPow).any fun (_,n) => (lit? n).any (· ≤ 16) then mkApp2 f (swap a b x) y
    else e
  | _ => e

/-- The atoms of a polynomial. -/
def atomsOf (e : Expr) : MetaM (Array Expr) := return (← (reify e).run #[]).2

/-- What the atom `a` is multiplied by in a polynomial, as a whole and then one by one. -/
def cofactors (e a : Expr) : MetaM (Array Expr) := do
  let (x,as) ← (reify e).run #[]
  let some i := as.findIdx? (· == a) | return #[]
  let own := x.norm.filter fun (_,l) => l.contains i
  if own.isEmpty || own.any fun (_,l) => l.count i > 1 then return #[]
  let own := own.map fun (c,l) => (c,l.erase i)
  let whole := build as own
  return if own.length = 1 then #[whole] else #[whole] ++ (own.map fun t => build as [t]).toArray

end Mono

theorem same_sub {a b c d : Nat} (h : a = c) (g : b = d) : a-b = c-d := by rw [h,g]

private partial def factors (e : Expr) : Array Expr :=
  match bin? e ``HMul.hMul with
  | some (a,b) => factors a ++ factors b
  | none => #[e]

/-- A product with sums among its factors: first the monomial, then the sums in a fixed order. -/
def factored (e : Expr) : M (Option (Expr × Expr)) := do
  let mut as := (← get).atoms
  let mut single := L 1
  let mut sums : Array (Mono.P × Expr) := #[]
  for t in factors e do
    if (bin? t ``HAdd.hAdd).isSome then
      let (r,as') ← (Mono.expand? t).run as
      as := as'
      let (p,as') ← (do return (← Mono.reify t).norm : Mono.R Mono.P).run as
      as := as'
      sums := sums.push (p,(r.map (·.2.1)).getD t)
    else single := mkNatMul single t
  let (r,as') ← (Mono.expand? single).run as
  modify ({· with atoms := as'})
  single := (r.map (·.2.1)).getD single
  let sorted := (sums.qsort fun a b => (compare (toString a.1) (toString b.1)).isLT).map (·.2)
  let all := if lit? single == some 1 then sorted else #[single] ++ sorted
  let some last := all.back? | return none
  let e' := all.pop.foldr mkNatMul last
  if e' == e then return none
  return (← Mono.equal? e e').map fun p => (e',p)

/-- A dividend or divisor in canonical form. A product by a sum over a literal stays a product,
because its factors say more about the quotient than its expansion does. -/
partial def ordered (e : Expr) (literal : Bool) : M (Option (Expr × Expr)) := do
  if let some (a,b) := bin? e ``HSub.hSub then
    let p ← ordered a false
    let q ← ordered b false
    if p.isNone && q.isNone then return none
    let (a',p) ← match p with | some r => pure r | none => pure (a,← mkEqRefl a)
    let (b',q) ← match q with | some r => pure r | none => pure (b,← mkEqRefl b)
    return some (mkNatSub a' b',mkAppN (mkConst ``same_sub) #[a,b,a',b',p,q])
  let product (e : Expr) : Bool := (e.find? fun t => match bin? t ``HMul.hMul with
    | some (a,b) => (lit? a).isNone && (lit? b).isNone
    | none => (bin? t ``HPow.hPow).isSome).isSome
  let sum := (bin? e ``HAdd.hAdd).isSome || (bin? e ``HMul.hMul).isSome
  unless sum do return none
  if literal && (bin? e ``HMul.hMul).isSome && (factors e).any fun t => (bin? t ``HAdd.hAdd).isSome then
    return ← factored e
  if literal && !product e then return none
  let s ← get
  let (r,as) ← (Mono.expand? e).run s.atoms
  set {s with atoms := as}
  return r.map fun (_,e',pf) => (e',pf)

theorem over_difference {e k a b c d : Nat} (h : e = k*(a-b)) (p : k*a = c) (q : k*b = d) : e = c-d := by
  rw [h,Nat.mul_sub,p,q]

theorem over_content {e k a b g c d : Nat} (h : e = k*(a-b)) (p : k*a = g*c) (q : k*b = g*d) : e = g*(c-d) := by
  rw [h,Nat.mul_sub,p,q,← Nat.mul_sub]

/-- A difference with a number that divides all of it: the number comes first, however the terms were written. The code
divides by `10^27*(a+1-r)` where the specification has `a*10^27 + 10^27 - r*10^27`. -/
private def content? (e : Expr) (fs : Array Expr) : M (Option (Expr × Expr)) := do
  let #[t] := fs.filter fun t => (lit? t).isNone | return none
  let some (a,b) := bin? t ``HSub.hSub | return none
  let k := L (fs.foldl (fun n t => n * (lit? t).getD 1) 1)
  let ((u,v),as) ← (do return ((← Mono.reify (mkNatMul k a)).norm,(← Mono.reify (mkNatMul k b)).norm) : Mono.R _).run
    (← get).atoms
  modify ({· with atoms := as})
  let g := (u ++ v).foldl (fun g (c,_) => Nat.gcd g c) 0
  if g ≤ 1 || u.isEmpty || v.isEmpty || u.length + v.length > 200 then return none
  let part (p : Mono.P) : Expr := Mono.build as (p.map fun (c,l) => (c/g,l))
  let (c,d) := (part u,part v)
  let e' := mkNatMul (L g) (mkNatSub c d)
  if e' == e then return none
  let some h ← Mono.equal? e (mkNatMul k t) | return none
  let some p ← Mono.equal? (mkNatMul k a) (mkNatMul (L g) c) | return none
  let some q ← Mono.equal? (mkNatMul k b) (mkNatMul (L g) d) | return none
  return some (e',mkAppN (mkConst ``over_content) #[e,k,a,b,L g,c,d,h,p,q])

/-- A divisor in canonical form. Products by a difference are taken apart here: `k*(a-b)` is
`k*a - k*b`. The bounds of a divisor matter less than its shape. A product of several differences stays a product,
because the result would depend on which of them comes first. -/
def orderedDivisor (e : Expr) (always := false) : M (Option (Expr × Expr)) := do
  let fs := factors e
  let some i := fs.findIdx? fun t => (bin? t ``HSub.hSub).isSome | ordered e false
  -- A literal factor stays: the product is linear already.
  let unknown := (fs.filter fun t => (lit? t).isNone).size
  let several := 1 < (fs.filter fun t => (bin? t ``HSub.hSub).isSome).size
  if fs.size = 1 || (unknown = 1 || several) && !always then
    if !always then if let some r ← content? e fs then return some r
    return ← ordered e false
  let some (a,b) := bin? fs[i]! ``HSub.hSub | return none
  let rest := fs.eraseIdxIfInBounds i
  let some first := rest[0]? | return none
  let k := rest[1:].foldl mkNatMul first
  let some h ← Mono.equal? e (mkNatMul k fs[i]!) | return none
  let side (t : Expr) : M (Expr × Expr) := do
    let t := mkNatMul k t
    match ← ordered t false with
    | some r => return r
    | none => return (t,← mkEqRefl t)
  let (c,p) ← side a
  let (d,q) ← side b
  return some (mkNatSub c d,mkAppN (mkConst ``over_difference) #[e,k,a,b,c,d,h,p,q])

/-- Rewrites the polynomials inside a term to sums of monomials, from the inside out. A difference
is one unknown, unless `apart` asks to take products by a difference apart. -/
def canonical (e : Expr) (apart := false) : M Simp.Result := fun ref => do
  let ctx ← Simp.mkContext {implicitDefEqProofs := false} #[] {}
  let post (e : Expr) : SimpM Simp.Step := do
    unless (bin? e ``HMul.hMul).isSome || (bin? e ``HAdd.hAdd).isSome || (bin? e ``HPow.hPow).isSome do
      return .done {expr := e}
    if e.hasLooseBVars then return .done {expr := e}
    if apart && (bin? e ``HMul.hMul).isSome && (factors e).any fun t => (bin? t ``HSub.hSub).isSome then
      match ← orderedDivisor e true ref with
      | some (e',pf) => return .done {expr := e', proof? := pf}
      | none => return .done {expr := e}
    let (r,as) ← (Mono.expand? e).run (← ref.get).atoms
    ref.modify ({· with atoms := as})
    match r with
    | some (_,e',pf) => return .done {expr := e', proof? := pf}
    | none => return .done {expr := e}
  return (← Simp.main e ctx {} {post}).1

mutual
/-- What `canonical` makes of a term, without the proof that both are equal. -/
partial def canonicalForm (e : Expr) (apart := false) : Mono.R Expr := do
  if e.hasLooseBVars then return e
  let sum := (bin? e ``HAdd.hAdd).isSome
  let product := (bin? e ``HMul.hMul).isSome
  unless sum || product || (bin? e ``HPow.hPow).isSome do return ← inside e apart
  let poly (e : Expr) : Mono.R Expr := do
    let p := (← Mono.reify e).norm
    let as ← get
    return if p.length > 200 then e else Mono.build as p
  if apart then
    let e ← inside e apart
    if product then
      let fs := factors e
      if let some i := fs.findIdx? fun t => (bin? t ``HSub.hSub).isSome then
        if let some (a,b) := bin? fs[i]! ``HSub.hSub then
          let rest := fs.eraseIdxIfInBounds i
          if let some first := rest[0]? then
            let k := rest[1:].foldl mkNatMul first
            return mkNatSub (← poly (mkNatMul k a)) (← poly (mkNatMul k b))
    return ← poly e
  let p := (← reified e).norm
  if p.length > 200 then return ← inside e apart
  return Mono.build (← get) p
where
  /-- `Mono.reify` with every atom in canonical form. -/
  reified (e : Expr) : Mono.R Mono.E := do
    if let some n := lit? e then return .num n
    if let some (a,b) := bin? e ``HAdd.hAdd then return .add (← reified a) (← reified b)
    if let some (a,b) := bin? e ``HMul.hMul then return .mul (← reified a) (← reified b)
    if let some (a,n) := bin? e ``HPow.hPow then
      if let some n := lit? n then if n ≤ 16 then return .pow (← reified a) n
    return .atom (← Mono.index (← inside e apart))
  /-- The canonical form of all parts, but not of the term itself. -/
  inside (e : Expr) (apart : Bool) : Mono.R Expr := match e with
    | .app f a => return e.updateApp! (← inside f apart) (← canonicalForm a apart)
    | .mdata _ a => return e.updateMData! (← canonicalForm a apart)
    | .forallE _ d b _ => return e.updateForallE! (← canonicalForm d apart) (← canonicalForm b apart)
    | _ => return e
end

/-- The same facts with every product written as it occurs first. A product is one unknown for the linear
solver, and in two spellings it would be two. The result is `none` if nothing changes. -/
def alike (facts : Array Expr) : M (Option (Array Expr)) := do
  let mut first : ExprMap (Expr × Expr) := {}
  let mut out := #[]
  let mut changed := false
  for f in facts do
    let mut p ← instantiateMVars (← inferType f)
    let mut pf := f
    if numeric p then
      for x in (linearAtoms p).toArray do
        if x.hasLooseBVars || (heads (fun e => (bin? e ``HMul.hMul).isSome) x).isEmpty then continue
        let (form,h) ← match (← get).forms.get? x with
          | some r => pure r
          | none =>
            let r ← canonical x
            let r := (r.expr,← r.getProof)
            modify fun s => {s with forms := s.forms.insert x r}
            pure r
        let some (y,h') := first.get? form | first := first.insert form (x,h)
        if y == x then continue
        let put (z : Expr) : Expr := p.replace fun e => if e == x then some z else none
        let F ← withLocalDeclD `n (mkConst ``Nat) fun n => mkLambdaFVars #[n] (put n)
        let q := put y
        let same ← mkCongrArg F (← mkEqTrans h (← mkEqSymm h'))
        pf := mkExpectedPropHint (← mkEqMP (← mkExpectedTypeHint same (← mkEq p q)) pf) q
        p := q
        changed := true
    out := out.push pf
  return if changed then some out else none

/-- The goal with a difference written as in the facts: `k*(a-b)` there may be `k*a - k*b` here. What
is known about a term is found by its form. -/
def aligned (t : Expr) : M (Option (Expr × Expr)) := do
  let sub (e : Expr) : Bool := !e.hasLooseBVars && ((bin? e ``HSub.hSub).any fun (a,_) => (lit? a).isNone) ||
    !e.hasLooseBVars && (bin? e ``HMul.hMul).isSome && (factors e).any fun t => (bin? t ``HSub.hSub).isSome
  let mine := (heads sub t).toArray
  if mine.isEmpty then return none
  let facts ← (← get).facts.mapM fun f => return ← instantiateMVars (← inferType f)
  let theirs := (facts.foldl (fun (s : ExprSet) p => (heads sub p).toArray.foldl (·.insert ·) s) {}).toArray
  let vars (e : Expr) := (collectFVars {} e).fvarSet
  for x in mine do
    if theirs.contains x then continue
    let own := vars x
    let mut form : Option Simp.Result := none
    for y in theirs do
      let vs := vars y
      unless vs.size = own.size && own.all vs.contains do continue
      let r ← match form with | some r => pure r | none => canonical x true
      form := some r
      let r' ← canonical y true
      unless r.expr == r'.expr do continue
      let h ← mkEqTrans (← r.getProof) (← mkEqSymm (← r'.getProof))
      let put (z : Expr) : Expr := t.replace fun e => if e == x then some z else none
      let F ← withLocalDeclD `n (mkConst ``Nat) fun n => mkLambdaFVars #[n] (put n)
      let t' := put y
      return some (t',← mkExpectedTypeHint (← mkCongrArg F h) (← mkEq t t'))
  return none

theorem le_of_eq_add {a b r : Nat} (h : b = a+r) : a ≤ b := h ▸ Nat.le_add_right a r
theorem sub_le_product {U V y c d K : Nat} (e : K = c-d) (h : U+y*d ≤ V+y*c) : U-V ≤ y*K := by
  rw [e,Nat.mul_sub]
  omega
theorem quotient_lt {X y K m : Nat} (h : X ≤ y*K) (hy : y < m) (pos : 0 < K) : X/m < K :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hy pos))
theorem quotient_lt_scaled {X y K m s n : Nat} (h : X ≤ y*K) (hy : y < m) (n_eq : Nat.beq (m*s) n = true)
    (pos : Nat.ble 1 s = true) : X/n < 1+K/s := by
  have pos := Nat.le_of_ble_eq_true pos
  rw [← Nat.eq_of_beq_eq_true n_eq,Nat.mul_comm,← Nat.div_div_eq_div_mul]
  refine Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right h)) ?_
  refine Nat.div_lt_of_lt_mul ?_
  refine Nat.div_lt_of_lt_mul ?_
  have := Nat.lt_mul_div_succ K pos
  calc y*K ≤ y*(s*(K/s+1)) := Nat.mul_le_mul_left y (Nat.le_of_lt this)
    _ < m*(s*(K/s+1)) := Nat.mul_lt_mul_of_pos_right hy (Nat.mul_pos pos (Nat.succ_pos _))
    _ = s*(m*(1+K/s)) := by rw [Nat.add_comm 1,Nat.mul_left_comm]

/-- `(U-V)/m < K` if some `y < m` has `U-V ≤ y*K` by the coefficients alone. A quotient is a word
then because the step of a solver is not larger than its state. -/
def byFactor (t : Expr) : M (Option Expr) := do
  let some (q,k) := rel? t ``LT.lt | return none
  let some (X,n) := bin? q ``HDiv.hDiv | return none
  let some N := lit? n | return none
  if N = 0 || (lit? k).isSome then return none
  let scaled := match bin? k ``HAdd.hAdd with
    | some (one,r) => if lit? one == some 1 then (bin? r ``HDiv.hDiv).bind fun (K,s) =>
        (lit? s).bind fun S => if 0 < S && N%S = 0 then some (K,S) else none else none
    | none => none
  let (K,m) := match scaled with | some (K,S) => (K,N/S) | none => (k,N)
  let (U,V) := match bin? X ``HSub.hSub with | some r => r | none => (X,L 0)
  let (K',same) ← match ← orderedDivisor K true with
    | some r => pure r
    | none => pure (K,← mkEqRefl K)
  let (c,d,same) := match bin? K' ``HSub.hSub with
    | some (c,d) => (c,d,same)
    | none => (K',L 0,same)
  for y in ← Mono.atomsOf U do
    unless (← hi y).any (·.1 < m) do continue
    let some (Y,hy) ← hi y | continue
    let left := mkNatAdd U (mkNatMul y d)
    let right := mkNatAdd V (mkNatMul y c)
    let some r ← Mono.minus? right left | continue
    let some e ← Mono.equal? right (mkNatAdd left r) | continue
    let le ← mkExpectedTypeHint (mkAppN (mkConst ``le_of_eq_add) #[left,right,r,e]) (mkNatLE left right)
    let h ← mkExpectedTypeHint (mkAppN (mkConst ``sub_le_product) #[U,V,y,c,d,K,same,le]) (mkNatLE X (mkNatMul y K))
    let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let below := mkAppN (mkConst ``lt_of_hi) #[L m,y,L Y,hy,yes]
    match scaled with
    | some (_,S) =>
      return some (← mkExpectedTypeHint (mkAppN (mkConst ``quotient_lt_scaled) #[X,y,K,L m,L S,n,h,below,yes,yes]) t)
    | none =>
      let (l,p) ← lo K
      if l = 0 then return none
      let pos := mkAppN (mkConst ``pos_of_lo) #[K,L l,p,yes]
      return some (← mkExpectedTypeHint (mkAppN (mkConst ``quotient_lt) #[X,y,K,n,h,below,pos]) t)
  return none

theorem le_of_same {a b x y : Nat} (e : a+y = b+x) (h : x ≤ y) : a ≤ b := by omega

/-- A comparison that is a known one, except for how sums and products are grouped. The facts have
their products expanded, and expanding the goal as well can take the solver long. If that is not enough, sums and
products inside of a difference or a quotient are grouped as well: the code and the specification write them in
their own ways, and both can be among the facts. -/
def known? (a b : Expr) : M (Option Expr) := do
  let product (e : Expr) := (e.find? fun e => (bin? e ``HMul.hMul).any fun (x,y) => (lit? x).isNone && (lit? y).isNone).isSome
  unless product a || product b do return none
  let vars (e : Expr) := (collectFVars {} e).fvarSet
  let own := vars (mkNatAdd a b)
  let mut goal : Option (Mono.P × Mono.P × Array Expr) := none
  let mut near := #[]
  for f in (← get).facts do
    let p ← instantiateMVars (← inferType f)
    let some (x,y) := (rel? p ``LE.le).orElse fun _ => (rel? p ``LT.lt).map fun (x,y) => (mkNatAdd x (L 1),y) | continue
    unless product x || product y do continue
    if (vars p).any fun v => !own.contains v then continue
    near := near.push (f,x,y)
    let (pa,pb,as) ← match goal with
      | some g => pure g
      | none =>
        let ((pa,pb),as) ← (do return ((← Mono.reify a).norm,(← Mono.reify b).norm) : Mono.R (Mono.P × Mono.P)).run #[]
        goal := some (pa,pb,as)
        pure (pa,pb,as)
    -- An atom that the goal does not have settles the question before anything is expanded.
    let ((x',y'),as') ← (do return (← Mono.reify x,← Mono.reify y) : Mono.R (Mono.E × Mono.E)).run as
    if as'.size > as.size then continue
    unless Mono.addP pa y'.norm == Mono.addP pb x'.norm do continue
    if let some e ← Mono.equal? (mkNatAdd a y) (mkNatAdd b x) then return some (mkAppN (mkConst ``le_of_same) #[a,b,x,y,e,f])
  -- what is inside of the atoms
  let some (_,_,atoms) := goal | return none
  unless atoms.any fun e => (e.find? fun e => (bin? e ``HMul.hMul).any fun (x,y) => (lit? x).isNone || (lit? y).isNone).isSome do return none
  let form (e : Expr) : Mono.R Mono.P := return (← Mono.reify (← canonicalForm e)).norm
  let ((pa,pb),as) ← (do return (← form a,← form b) : Mono.R (Mono.P × Mono.P)).run #[]
  for (f,x,y) in near do
    let ((px,py),as') ← (do return (← form x,← form y) : Mono.R (Mono.P × Mono.P)).run as
    if as'.size > as.size then continue
    unless Mono.addP pa py == Mono.addP pb px do continue
    let r ← canonical (mkNatAdd a y)
    let r' ← canonical (mkNatAdd b x)
    unless r.expr == r'.expr do continue
    return some (mkAppN (mkConst ``le_of_same) #[a,b,x,y,← mkEqTrans (← r.getProof) (← mkEqSymm (← r'.getProof)),f])
  return none

end Hence.Core.Tactic
