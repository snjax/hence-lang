import Hence.Core.Tactic.Chain
import Hence.Core.Tactic.Samples
import Hence.Core.Tactic.Shared
import Hence.Core.Tactic.Solver

/-!
Bounds, removal of wraps and closing steps for conditions over words.

Facts are normalized in order and recorded in a table of inequalities. A bound for a term is
computed from its structure and from the table, always with a proof. A word operation loses its
modulus when the bound allows it. What remains is ordinary arithmetic over `Nat`.
-/
namespace Hence.Core.Tactic
open Lean Meta

def mkNatLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) Nat.mkType Nat.mkInstLT a b
def mkNatMod (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HMod.hMod [0,0,0]) Nat.mkType Nat.mkType Nat.mkType Nat.mkInstHMod a b
def mkNatDiv (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HDiv.hDiv [0,0,0]) Nat.mkType Nat.mkType Nat.mkType Nat.mkInstHDiv a b

/-- Inequalities by term: `above e` lists `(t, proof of e ≤ t)`, `below e` lists `(t, proof of t ≤ e)`. -/
structure State where
  above : ExprMap (Array (Expr × Expr)) := {}
  below : ExprMap (Array (Expr × Expr)) := {}
  /-- Proofs of all normalized facts, for the linear solver. -/
  facts : Array Expr := #[]
  /-- Facts that were replaced, each with those that say the same now. Bounds noted from it can still be in `facts`. -/
  gone : Array (Expr × Array Expr) := #[]
  hi : ExprMap (Option (Nat × Expr)) := {}
  lo : ExprMap (Nat × Expr) := {}
  /-- Known optima: greatest or least, condition, value, proof. -/
  optima : Array (Bool × Expr × Expr × Expr) := #[]
  /-- Atoms of all polynomials seen so far. Their order fixes the order of monomials. -/
  atoms : Array Expr := #[]
  /-- The canonical forms of the products in the facts, with proofs. -/
  forms : ExprMap (Expr × Expr) := {}
  /-- Loop invariants as they were stated, with proofs. -/
  raw : Array (Expr × Expr) := #[]
  /-- Values of terms as they are written, before any normalization. -/
  known : ExprMap (Expr × Expr) := {}
  /-- Concrete values that satisfy every fact, and the conditions for more of them. -/
  problem : Option Refute.Problem := none
  models : Array Refute.Env := #[]
  /-- The last choices that were known before an assumption that none of them satisfies. -/
  before : Array Refute.Env := #[]
  /-- Conditions that no values were found against. More facts only leave fewer values, so nobody looks again. -/
  unbroken : ExprSet := {}
  /-- Tests of facts that are not learned yet, when no values are known that satisfy all facts. -/
  coming : Array (Expr × Array (Refute.Code Bool)) := #[]
  /-- Equations `v = t` for variables that occur nowhere else: they are replaced and forgotten. -/
  eqs : Array (Expr × Expr × Expr) := #[]
  /-- The operations as the code states them, before any normalization. -/
  code : VarMap (Expr × Expr) := {}
  /-- The variables of sequences whose conditions did not hold when the facts were learned. -/
  pending : VarSet := {}
  /-- Divisors of sequences for which nothing says whether they are zero. -/
  divisors : ExprSet := {}
  /-- Definitions `v = t` of opaque terms, with proofs. -/
  defs : ExprMap (Expr × Expr) := {}
  /-- Values that the code chose, by the word that holds them. The word stands for the choice in every other fact. -/
  named : ExprMap (Expr × Expr) := {}
  /-- Whether such words keep their names: the option `hence.core.names`, read once at the start of a run. -/
  names : Bool := false
  /-- The same for quotients: the option `hence.core.quotients`. -/
  shares : Bool := false
  /-- Propositions known to hold or to fail. -/
  truths : ExprMap (Bool × Expr) := {}
  /-- Terms whose bounds are being computed, with their depth. -/
  active : ExprMap Nat := {}
  /-- The active terms that the present computation came back to, as a set of bits by their depth. -/
  hits : Nat := 0
  /-- Bounds that are not final, with the active terms that they came back to. While these are active another
  computation would come back to them as well and find nothing more. -/
  open_ : ExprMap (Option (Nat × Expr) × Nat) := {}
  /-- The terms in `open_`, by the innermost active term that they came back to. -/
  waiting : Array (Array Expr) := #[]
  /-- Bounds stay valid while the table grows, so a rebuild keeps them until its end. -/
  keep : Bool := false
  /-- Variables of the goal: at first only the facts about them are used. -/
  focus : Option VarSet := none
  /-- Searches in a row that found no values against a condition, and how many conditions go without one. -/
  barren : Nat := 0
  pause : Nat := 0
  /-- Reading a part of a term under an assumption. Only cheap questions are asked there. -/
  inside : Bool := false
  /-- Proving a part of a comparison of two products, which `stocks` does not take apart once more. -/
  apart : Bool := false
  /-- How many more conditions may be decided from the facts instead of by a case distinction. -/
  decisions : Nat := 16
  /-- Results of the linear solver on side conditions. -/
  asked : ExprMap (Option Expr) := {}
  /-- The canonical forms of the comparisons on which the last and longest step was spent, with these comparisons.
  The answer stands in `asked`, and nobody knows it any more once a new fact has taken it out there. -/
  spent : ExprMap Expr := {}
  /-- Products of which the code computes the high half too, as the code writes them. -/
  halves : ExprSet := {}
  /-- Such products in their normal form, and all numbers whose high word stands in the facts. No long search asks whether
  one of them is a word: see `twoWords`. -/
  long : ExprSet := {}
  /-- Comparisons without an answer so far whose long search waits until all facts are gathered. -/
  later : Array Expr := #[]
  /-- Comparisons that this attempt passes over, since the path could not decide them. -/
  undecided : ExprSet := {}
  /-- Comparisons without an answer so far, also those asked without one of the facts. -/
  failed : ExprSet := {}
  /-- Terms that no rule changes with the present facts. Values of variables stand in many facts, and
  without this every fact would work through them again. -/
  normal : ExprSet := {}
  /-- Terms with a new bound or value since `normal` was last looked through: `true` for a bound from above. -/
  touched : Array (Bool × Expr) := #[]
  /-- The facts are being gathered: `settle` is going to read all of them again. -/
  gathering : Bool := false
  /-- The assumptions under which a part of a term is read now. -/
  assumed : List Expr := []
  /-- The number of each such assumption, in the order of their first arrival. -/
  arrived : ExprMap Nat := {}
  /-- Terms that a set of assumptions does not change with the present facts, see `State.reading`. The conditions of
  a long statement are read under each other, so the same question comes back from many sides. -/
  fruitless : ExprSet := {}

/-- The question what `q` becomes under `p` and the present assumptions, whatever their order. All of them have arrived. -/
def State.reading (s : State) (p q : Expr) : Expr :=
  let ps := if s.assumed.contains p then s.assumed else p :: s.assumed
  mkApp ((ps.toArray.qsort fun a b => s.arrived.getD a 0 < s.arrived.getD b 0).foldl mkApp (mkConst `reading)) q

abbrev M := StateRefT State MetaM

/-- Something new is known that may change any term. -/
def renewed : M Unit := modify ({· with normal := {}, fruitless := {}, touched := #[]})

/-- Whether one of the terms occurs in `e`. Equal parts are looked through once. -/
private partial def meets (keys : ExprSet) (e : Expr) : StateM (ExprMap Bool) Bool := do
  if keys.contains e then return true
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .app f a => if ← meets keys a then pure true else meets keys f
    | .lam _ a b _ | .forallE _ a b _ => if ← meets keys a then pure true else meets keys b
    | .mdata _ a => meets keys a
    | _ => return false
  modify (·.insert e r)
  return r

/-- A new fact changes the terms that it gives a bound or a value, and those that are bounded by them. Normal
forms and questions without any of these stay while the facts are gathered. A fact gives a new bound to few terms,
although it shares unknowns with most. It can also say something about a sum in another arrangement, so everything is
read again once all facts are there, and after every fact that comes later. -/
def reread : M Unit := do
  let s ← get
  unless s.gathering do return ← renewed
  if s.touched.isEmpty then return
  if s.normal.isEmpty && s.fruitless.isEmpty then set {s with touched := #[]}; return
  let mut keys : ExprSet := {}
  let mut seen : ExprMap Unit × ExprMap Unit := ({},{})
  let mut todo := s.touched
  while !todo.isEmpty do
    let (up,e) := todo.back!
    todo := todo.pop
    if (lit? e).isSome || (if up then seen.1 else seen.2).contains e then continue
    seen := if up then (seen.1.insert e (),seen.2) else (seen.1,seen.2.insert e ())
    keys := keys.insert e
    for (u,_) in ((if up then s.below else s.above).get? e).getD #[] do todo := todo.push (up,u)
  let keep (es : ExprSet) : StateM (ExprMap Bool) ExprSet :=
    es.toArray.foldlM (init := {}) fun out e => return if ← meets keys e then out else out.insert e
  let (normal,fruitless) := ((return (← keep s.normal,← keep s.fruitless) : StateM _ _).run' {}).run
  set {s with touched := #[], normal, fruitless}

private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

/-- What is known of a term without a computation: a bound that is not final, or nothing if the term is active. -/
private def met (tag : Expr) : M (Option (Option (Nat × Expr))) := do
  let s ← get
  if let some d := s.active[tag]? then
    set {s with hits := s.hits ||| 2^d}
    return some none
  let some (best,on) := s.open_[tag]? | return none
  set {s with hits := s.hits ||| on}
  return some best

/-- Starts the computation for a term. -/
private def enter (tag : Expr) : M (Nat × Nat) := do
  let s ← get
  let d := s.active.size
  set {s with active := s.active.insert tag d, hits := 0}
  return (d,s.hits)

/-- Ends it. The result is final unless it depends on a term further out that is not done. Then it is kept until the
first of these terms is done: in facts that lead back to each other nearly every bound is of this kind, and to
compute each again wherever it occurs takes a time that doubles with every fact. -/
private def leave (tag : Expr) (d outer : Nat) (best : Option (Nat × Expr)) : M Bool := do
  let s ← get
  let on := s.hits % 2^d
  let gone := s.waiting.getD d #[]
  let mut open_ := gone.foldl (·.erase ·) s.open_
  let mut waiting := if gone.isEmpty then s.waiting else s.waiting.set! d #[]
  if on ≠ 0 then
    open_ := open_.insert tag (best,on)
    let k := on.log2
    if waiting.size ≤ k then waiting := waiting ++ Array.replicate (k+1-waiting.size) #[]
    waiting := waiting.modify k (·.push tag)
  set {s with active := s.active.erase tag, hits := outer ||| on, open_, waiting}
  return on = 0

/-- Whether a part of a term is a share `x*y/z` with an unknown `z`. How large it is depends on `x ≤ z`. -/
private def hasShare (e : Expr) : Bool :=
  (e.find? fun x => match bin? x ``HDiv.hDiv with
    | some (a,b) => (bin? a ``HMul.hMul).isSome && (lit? b).isNone
    | none => false).isSome

/-- Whether the condition `c` compares one of the arms `a` and `b`, as in a cap `if K < x then K else x` or a floor. Then
the arm has a bound that it does not have elsewhere. -/
def capped (c a b : Expr) : Bool :=
  let q := c.not?.getD c
  (rel? q ``LT.lt <|> rel? q ``LE.le).any fun (x,y) =>
    #[a,b].any fun e => (lit? e).isNone && !e.hasLooseBVars && (e == x || e == y)

/-- Whether this attempt uses the bounds of caps. If not, the path learns that there was one. -/
private def caps : M Bool := do
  if Verify.hence.core.caps.get (← getOptions) then return true
  if let some store := (← Undecided.known).found then store.modify ({· with capped := true})
  return false

/-- What a comparison says for the table of bounds: `x ≤ y` with a proof. -/
private def comparisons (p h : Expr) : Array (Expr × Expr × Expr) :=
  let less (x y h : Expr) := #[(x,y,C ``Nat.le_of_lt #[x,y,h]),(mkNatAdd x (L 1),y,h)]
  match rel? p ``LT.lt, rel? p ``LE.le, eq? p, p.not? with
  | some (x,y),_,_,_ => less x y h
  | _,some (x,y),_,_ => #[(x,y,h)]
  | _,_,some (x,y),_ => #[(x,y,C ``Nat.le_of_eq #[x,y,h]),(y,x,C ``Nat.le_of_eq #[y,x,mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Nat,x,y,h]])]
  | _,_,_,some q => match rel? q ``LT.lt, rel? q ``LE.le with
    | some (x,y),_ => #[(y,x,C ``Nat.le_of_not_lt #[x,y,h])]
    | _,some (x,y) => less y x (C ``Nat.lt_of_not_le #[x,y,h])
    | _,_ => #[]
  | _,_,_,_ => #[]

/-- Runs `k` with one more comparison in the table. The bounds of terms that contain a side of it are
computed again, and none of the new ones stays. The proof becomes a function of the comparison. -/
private def under (p : Expr) (k : M (Option (Nat × Expr))) : M (Option (Nat × Expr)) :=
  withLocalDeclD `h p fun h => do
    let s ← get
    let new := comparisons p h
    let sides := new.map (·.1) ++ new.map (·.2.1)
    let free (e : Expr) := (e.find? fun x => !x.isLit && (lit? x).isNone && sides.contains x).isNone
    let push (m : ExprMap (Array (Expr × Expr))) (e t pf : Expr) := m.insert e ((m.getD e #[]).push (t,pf))
    set {s with
      hi := s.hi.filter fun e _ => free e
      lo := s.lo.filter fun e _ => free e
      above := new.foldl (fun m (x,y,pf) => push m x y pf) s.above
      below := new.foldl (fun m (x,y,pf) => push m y x pf) s.below
      open_ := {}, waiting := #[]}
    let r ← k
    modify ({· with hi := s.hi, lo := s.lo, above := s.above, below := s.below, open_ := s.open_, waiting := s.waiting})
    r.mapM fun (n,pf) => return (n,← mkLambdaFVars #[h] pf)

/-- `a ≤ b` by the table of comparisons alone, over a few of them. It asks for no bounds, so it can be asked for every
factor of a dividend. -/
def listed (above : ExprMap (Array (Expr × Expr))) (a b : Expr) (depth : Nat := 3) : Option Expr :=
  if a == b then some (C ``Nat.le_refl #[a]) else match depth with
  | 0 => none
  | depth+1 =>
    let known := above.getD a #[]
    (known.find? (·.1 == b)).map (·.2) <|>
    (known.findSome? fun (t,pf) => if (lit? t).isSome then none else (listed above t b depth).map fun q => C ``Nat.le_trans #[a,t,b,pf,q]) <|>
    ((bin? a ``HSub.hSub).bind fun (x,y) => (listed above x b depth).map fun p => C ``Nat.le_trans #[a,x,b,C ``Nat.sub_le #[x,y],p]) <|>
    ((bin? a ``HDiv.hDiv).bind fun (x,y) => (listed above x b depth).map fun p => C ``Nat.le_trans #[a,x,b,C ``Nat.div_le_self #[x,y],p])

mutual
/-- Least known literal `n` with a proof of `e ≤ n`. -/
partial def hi (e : Expr) : M (Option (Nat × Expr)) := do
  if let some n := lit? e then return some (n,C ``hi_lit #[e,L n,yes])
  if let some r := (← get).hi[e]? then return r
  let tag := mkApp (mkConst `hi) e
  if let some best ← met tag then return best
  let (d,outer) ← enter tag
  let mut best ← hiShape e
  for (t,pf) in (← get).above.getD e #[] do
    if let some (n,p) ← hi t then
      if best.all (n < ·.1) then best := some (n,C ``hi_trans #[e,t,L n,pf,p])
  if ← leave tag d outer best then modify fun s => {s with hi := s.hi.insert e best}
  return best

/-- What a share `x*y/z` of an amount is at most: the amount. -/
partial def amounts (e : Expr) : M (Array (Expr × Expr)) := do
  let some (n,z) := bin? e ``HDiv.hDiv | return #[]
  let some (x,y) := bin? n ``HMul.hMul | return #[]
  let mut out := #[]
  for (part,all,rule) in [(x,y,``mul_div_le_right),(y,x,``mul_div_le_left)] do
    if (bin? all ``HSub.hSub).isSome then
      if let some le ← quickLe part z then out := out.push (all,C rule #[x,y,z,le])
  return out

/-- The bound of an arm `e` of a cap where `p` holds: its own, or that of a number which `p` puts above it. The proof is a
function of `p`. The table stays as it is, so nothing is computed anew, unlike with `under`. -/
partial def hiArm (p e : Expr) : M (Option (Nat × Expr)) :=
  withLocalDeclD `h p fun h => do
    let mut best ← hi e
    for (x,y,le) in comparisons p h do
      unless x == e do continue
      if let some (n,q) ← hi y then
        if best.all (n < ·.1) then best := some (n,C ``hi_trans #[e,y,L n,le,q])
    best.mapM fun (n,pf) => return (n,← mkLambdaFVars #[h] pf)

/-- The same from below. -/
partial def loArm (p e : Expr) : M (Option (Nat × Expr)) :=
  withLocalDeclD `h p fun h => do
    let mut best ← lo e
    for (x,y,le) in comparisons p h do
      unless y == e do continue
      let (n,q) ← lo x
      if best.1 < n then best := (n,C ``Nat.le_trans #[L n,x,e,q,le])
    return some (best.1,← mkLambdaFVars #[h] best.2)

partial def hiShape (e : Expr) : M (Option (Nat × Expr)) := do
  let two (a b : Expr) := do return (← hi a,← hi b)
  if let some (a,b) := bin? e ``HAdd.hAdd then
    let (some (A,p),some (B,q)) ← two a b | return none
    let mut best := (A+B,C ``hi_add #[a,b,L A,L B,L (A+B),p,q,yes])
    -- One of the two takes only what the other leaves.
    for (x,r,X,(R,q),rule) in [(a,b,A,(B,q),``hi_shared),(b,a,B,(A,p),``hi_shared')] do
      if X = 0 || R = 0 then continue
      for (t,h) in (← get).above.getD x #[] ++ (← amounts x) do
        let some (w,g) := takes? t r | continue
        let some (W,p) ← hi w | continue
        let m := max W R
        if m < best.1 then
          best := (m,C rule #[x,r,w,L m,C ``Nat.le_trans #[x,t,mkNatSub w r,h,g],
            C ``hi_weaken #[w,L W,L m,p,yes],C ``hi_weaken #[r,L R,L m,q,yes]])
    return some best
  if let some (a,b) := bin? e ``HMul.hMul then
    let (some (A,p),some (B,q)) ← two a b | return none
    if (A*B).log2 > 4096 then return none
    return some (A*B,C ``hi_mul #[a,b,L A,L B,L (A*B),p,q,yes])
  if let some (a,b) := bin? e ``HSub.hSub then
    let some (A,p) ← hi a | return none
    let (B,q) ← lo b
    if B = 0 then return some (A,C ``hi_sub #[a,b,L A,p])
    return some (A-B,C ``hi_sub' #[a,b,L A,L B,L (A-B),p,q,yes])
  if let some (a,b) := bin? e ``HDiv.hDiv then
    let mut best := none
    if let some (A,p) ← hi a then
      let (B,q) ← lo b
      best := some (if B = 0 then (A,C ``hi_div' #[a,b,L A,p])
        else (A/B,C ``hi_div #[a,b,L A,L B,L (A/B),p,q,yes,yes]))
    -- A share of an amount is at most the amount.
    if let some (x,y) := bin? a ``HMul.hMul then
      for (n,x,y) in [(``mul_div_le_right,x,y),(``mul_div_le_left,y,x)] do
        if let some (Y,p) ← hi y then
          if best.all (Y < ·.1) then
            if let some le ← quickLe x b then
              let (u,v) := if n == ``mul_div_le_right then (x,y) else (y,x)
              best := some (Y,C ``hi_trans #[e,y,L Y,C n #[u,v,b,le],p])
    -- The same for several terms, as in a share that rounds up.
    if (lit? b).isNone && (best.isNone || (bin? a ``HMul.hMul).isNone) then
      let (n,c) := (bin? a ``HSub.hSub).getD (a,L 0)
      if let some (K,p) ← multiple n b then
        let (one,pos) ← lo c
        let (n',pf) := if 0 < one && 0 < K then (K-1,C ``share_less #[n,c,b,L K,L (K-1),p,C ``lo_weaken #[c,L one,L 1,pos,yes],yes])
          else if n == a then (K,C ``share_times #[a,b,L K,p]) else (K,C ``share_times #[a,b,L K,C ``multiple_sub #[n,c,b,L K,p]])
        if best.all (n' < ·.1) then best := some (n',pf)
    -- A dividend below a multiple of the divisor.
    if (lit? b).isNone then
      let offer (M : Nat) (r : Name) (pf : Expr) (best : Option (Nat × Expr)) :=
        if 0 < M && best.all (M-1 < ·.1) then some (M-1,C r #[a,b,L (M-1),L M,pf,yes]) else best
      for (t,pf) in (← get).above.getD (mkNatAdd a (L 1)) #[] do
        if let some (x,y) := bin? t ``HMul.hMul then
          if let some M := lit? x then if y == b then best := offer M ``hi_share pf best
          if let some M := lit? y then if x == b then best := offer M ``hi_share' pf best
      let M := EVM.modulus
      for (t,pf) in (← get).above.getD (mkNatAdd (mkNatDiv a (L M)) (L 1)) #[] do
        if t == b then best := offer M ``hi_double pf best
    return best
  if let some (a,b) := bin? e ``HMod.hMod then
    let mut best := none
    if let some (B,q) ← hi b then
      let (l,p) ← lo b
      if 0 < l then best := some (B-1,C ``hi_mod' #[a,b,L B,q,C ``pos_of_lo #[b,L l,p,yes]])
    if let some (A,p) ← hi a then
      if best.all (A < ·.1) then best := some (A,C ``hi_mod #[a,b,L A,p])
    return best
  if let some (a,n) := bin? e ``HPow.hPow then
    let some k := lit? n | do
      let (some (A,p),some (N,q)) ← two a n | return none
      if A = 0 || (A.log2+1)*N > 4096 then return none
      return some (A^N,C ``hi_power #[a,L A,n,L N,L (A^N),p,q,yes,yes])
    let some (A,p) ← hi a | return none
    if A.log2 * k > 4096 then return none
    return some (A^k,C ``hi_pow #[a,L A,L (A^k),n,p,yes])
  if let some (a,b) := bin? e ``HAnd.hAnd then
    match ← two a b with
    | (some (A,p),some (B,q)) =>
      return some (if A ≤ B then (A,C ``hi_and_left #[a,b,L A,p]) else (B,C ``hi_and_right #[a,b,L B,q]))
    | (some (A,p),none) => return some (A,C ``hi_and_left #[a,b,L A,p])
    | (none,some (B,q)) => return some (B,C ``hi_and_right #[a,b,L B,q])
    | _ => return none
  for (op,rule) in [(``HOr.hOr,``hi_or),(``HXor.hXor,``hi_xor)] do
    if let some (a,b) := bin? e op then
      let (some (A,p),some (B,q)) ← two a b | return none
      let n := (max A B).log2+1
      return some (2^n-1,← mkExpectedTypeHint (C rule #[a,b,L A,L B,L n,p,q,yes,yes])
        (← mkAppM ``LE.le #[e,L (2^n-1)]))
  match e with
  | .app (.app (.const ``EVM.flag _) p) d => return some (1,mkApp2 (mkConst ``hi_flag) p d)
  | .app (.app (.app (.app (.app (.const ``ite _) t) c) d) a) b =>
    unless t.isConstOf ``Nat do return none
    let shares := hasShare a || hasShare b
    let use ← if shares then pure true else if capped c a b then caps else pure false
    if use then
      -- The case says how far a share has come, and what a cap leaves.
      let not := mkNot c
      let some (A,p) ← (if shares then under c (hi a) else hiArm c a) | return none
      let some (B,q) ← (if shares then under not (hi b) else hiArm not b) | return none
      let m := max A B
      let weaken (p x : Expr) (X : Nat) (h : Expr) := Expr.lam `h p (C ``hi_weaken #[x,L X,L m,.app h (.bvar 0),yes]) .default
      return some (m,C ``hi_cases #[a,b,L m,c,d,weaken c a A p,weaken not b B q])
    let (some (A,p),some (B,q)) ← two a b | return none
    let m := max A B
    return some (m,C ``hi_ite #[a,b,L m,c,d,C ``hi_weaken #[a,L A,L m,p,yes],C ``hi_weaken #[b,L B,L m,q,yes]])
  | .app (.app (.app (.app (.const ``Min.min _) t) _) a) b =>
    unless t.isConstOf ``Nat do return none
    match ← two a b with
    | (some (A,p),some (B,q)) =>
      return some (if A ≤ B then (A,C ``hi_min_left #[a,b,L A,p]) else (B,C ``hi_min_right #[a,b,L B,q]))
    | (some (A,p),none) => return some (A,C ``hi_min_left #[a,b,L A,p])
    | (none,some (B,q)) => return some (B,C ``hi_min_right #[a,b,L B,q])
    | _ => return none
  | .app (.app (.app (.app (.const ``Max.max _) t) _) a) b =>
    unless t.isConstOf ``Nat do return none
    let (some (A,p),some (B,q)) ← two a b | return none
    let m := max A B
    return some (m,C ``hi_max #[a,b,L m,C ``hi_weaken #[a,L A,L m,p,yes],C ``hi_weaken #[b,L B,L m,q,yes]])
  | _ => return none

/-- Greatest known literal `n` with a proof of `n ≤ e`. -/
partial def lo (e : Expr) : M (Nat × Expr) := do
  if let some n := lit? e then return (n,C ``lo_lit #[e,L n,yes])
  if let some r := (← get).lo[e]? then return r
  let zero := (0,C ``lo_zero #[e])
  let tag := mkApp (mkConst `lo) e
  if let some best ← met tag then return best.getD zero
  let (d,outer) ← enter tag
  let mut best ← loShape e zero
  for (t,pf) in (← get).below.getD e #[] do
    let (n,p) ← lo t
    if best.1 < n then best := (n,C ``Nat.le_trans #[L n,t,e,p,pf])
  if ← leave tag d outer (some best) then modify fun s => {s with lo := s.lo.insert e best}
  return best

/-- A number `K` with `e ≤ K*z`, from the terms and factors of `e` that are at most `z`. -/
partial def multiple (e z : Expr) : M (Option (Nat × Expr)) := do
  if let some n := lit? e then
    let (k,p) ← lo z
    if k = 0 then return none
    let K := (n+k-1)/k
    return some (K,C ``multiple_lit #[e,L k,z,L K,p,yes])
  let sum := bin? e ``HAdd.hAdd
  let product := bin? e ``HMul.hMul
  if let some p := listed (← get).above e z then return some (1,C ``multiple_one #[e,z,p])
  if let some (a,b) := sum then
    let some (A,p) ← multiple a z | return none
    let some (B,q) ← multiple b z | return none
    return some (A+B,C ``multiple_add #[a,b,z,L A,L B,L (A+B),p,q,yes])
  if let some (a,b) := bin? e ``HSub.hSub then
    let some (A,p) ← multiple a z | return none
    return some (A,C ``multiple_sub #[a,b,z,L A,p])
  if let some (a,b) := product then
    let mut best := none
    if let some (B,q) ← multiple b z then
      if let some (A,p) ← hi a then
        if (A*B).log2 ≤ 4096 then best := some (A*B,C ``multiple_right #[a,b,z,L A,L B,L (A*B),p,q,yes])
    if let some (A,p) ← multiple a z then
      if let some (B,q) ← hi b then
        if (A*B).log2 ≤ 4096 && best.all (A*B < ·.1) then
          best := some (A*B,C ``multiple_left #[a,b,z,L A,L B,L (A*B),p,q,yes])
    return best
  return none

/-- `b+K ≤ e` if `b` is a summand of `e`: `K` is what the other summands are at least. -/
partial def beside (e b : Expr) : M (Option (Nat × Expr)) := do
  if e == b then return some (0,C ``Nat.le_refl #[mkNatAdd b (L 0)])
  let some (u,v) := bin? e ``HAdd.hAdd | return none
  if let some (K,h) ← beside u b then
    let (V,q) ← lo v
    return some (K+V,C ``beside_left #[b,u,v,L K,L V,h,q])
  if let some (K,h) ← beside v b then
    let (U,q) ← lo u
    return some (K+U,C ``beside_right #[b,u,v,L K,L U,h,q])
  return none

partial def loShape (e : Expr) (zero : Nat × Expr) : M (Nat × Expr) := do
  if let some (a,b) := bin? e ``HAdd.hAdd then
    let (A,p) ← lo a; let (B,q) ← lo b
    return (A+B,C ``lo_add #[a,b,L A,L B,L (A+B),p,q,yes])
  if let some (a,b) := bin? e ``HMul.hMul then
    let (A,p) ← lo a; let (B,q) ← lo b
    if (A*B).log2 > 4096 then return zero
    return (A*B,C ``lo_mul #[a,b,L A,L B,L (A*B),p,q,yes])
  if let some (a,b) := bin? e ``HSub.hSub then
    let (A,p) ← lo a
    if let some (B,q) ← hi b then
      if B < A then return (A-B,C ``lo_sub #[a,b,L A,L B,L (A-B),p,q,yes])
    for (t,h) in (← get).below.getD a #[] do
      if let some (x,k) := bin? t ``HAdd.hAdd then
        if x == b then
          let (K,q) ← lo k
          if 0 < K then return (K,C ``lo_gap #[a,b,k,L K,h,q])
    -- A share of the way from `a` to another number does not go beyond that number.
    if 0 < A then
      if let some (n,w) := bin? b ``HDiv.hDiv then
        if let some (u,v) := bin? n ``HMul.hMul then
          for (way,part,rule) in [(u,v,``mul_div_le_left),(v,u,``mul_div_le_right)] do
            if let some (x,y) := bin? way ``HSub.hSub then
              if x == a then
                let (Y,q) ← lo y
                if 0 < Y then
                  if let some le ← quickLe part w then
                    let m := min A Y
                    return (m,C ``lo_back #[a,y,L m,b,C rule #[u,v,w,le],C ``lo_weaken #[a,L A,L m,p,yes],C ``lo_weaken #[y,L Y,L m,q,yes]])
    return zero
  if let some (a,b) := bin? e ``HDiv.hDiv then
    let (A,p) ← lo a; let (l,pos) ← lo b
    if l = 0 then return zero
    if let some (B,q) ← hi b then
      if B ≤ A then return (A/B,C ``lo_div #[a,b,L A,L B,L (A/B),p,q,C ``pos_of_lo #[b,L l,pos,yes],yes])
    -- The divisor is at most the dividend, and only a fact says so.
    if let some le := listed (← get).above b a then
      return (1,C ``lo_whole #[a,b,le,C ``lo_weaken #[b,L l,L 1,pos,yes]])
    -- A quotient that is rounded up, `(x+b-1)/b`, is not zero if `x` is not.
    if let some (n,c) := bin? a ``HSub.hSub then
      if let some c := lit? c then
        if let some (K,h) ← beside n b then
          if c ≤ K then return (1,C ``lo_up #[b,n,L c,L K,h,yes,C ``lo_weaken #[b,L l,L 1,pos,yes]])
    return zero
  if let some (a,n) := bin? e ``HPow.hPow then
    let (A,p) ← lo a
    let some k := lit? n | do
      if A = 0 then return zero
      return (1,C ``lo_power #[a,n,C ``lo_weaken #[a,L A,L 1,p,yes]])
    if A.log2 * k > 4096 then return zero
    return (A^k,C ``lo_pow #[a,L A,L (A^k),n,p,yes])
  match e with
  | .app (.app (.app (.app (.app (.const ``ite _) t) c) d) a) b =>
    unless t.isConstOf ``Nat do return zero
    let shares := hasShare a || hasShare b
    let use ← if shares then pure true else if capped c a b then caps else pure false
    if use then
      let not := mkNot c
      let some (A,p) ← (if shares then under c (some <$> lo a) else loArm c a) | return zero
      let some (B,q) ← (if shares then under not (some <$> lo b) else loArm not b) | return zero
      let m := min A B
      if m = 0 then return zero
      let weaken (p x : Expr) (X : Nat) (h : Expr) := Expr.lam `h p (C ``lo_weaken #[x,L X,L m,.app h (.bvar 0),yes]) .default
      return (m,C ``lo_cases #[a,b,L m,c,d,weaken c a A p,weaken not b B q])
    let (A,p) ← lo a; let (B,q) ← lo b
    let m := min A B
    return (m,C ``lo_ite #[a,b,L m,c,d,C ``lo_weaken #[a,L A,L m,p,yes],C ``lo_weaken #[b,L B,L m,q,yes]])
  | .app (.app (.app (.app (.const ``Max.max _) t) _) a) b =>
    unless t.isConstOf ``Nat do return zero
    let (A,p) ← lo a; let (B,q) ← lo b
    return if A ≥ B then (A,C ``lo_max_left #[a,b,L A,p]) else (B,C ``lo_max_right #[a,b,L B,q])
  | _ => return zero

/-- `a ≤ b` from bounds, the table and monotonicity, without the linear solver. -/
partial def quickLe (a b : Expr) (depth : Nat := 4) : M (Option Expr) := do
  if a == b then return some (C ``Nat.le_refl #[a])
  if let some (A,p) ← hi a then
    let (B,q) ← lo b
    if A ≤ B then return some (C ``le_of_ends #[a,b,L A,L B,p,q,yes])
  for (t,pf) in (← get).above.getD a #[] do
    if t == b then return some pf
  if depth = 0 then return none
  for (t,pf) in (← get).above.getD a #[] do
    if (lit? t).isNone then
      if let some q ← quickLe t b (depth-1) then return some (C ``Nat.le_trans #[a,t,b,pf,q])
  if let some (x,y) := bin? a ``HDiv.hDiv then
    if let some (u,v) := bin? x ``HMul.hMul then
      if let some p ← quickLe v b (depth-1) then
        if let some q ← quickLe u y (depth-1) then
          return some (C ``Nat.le_trans #[a,v,b,C ``mul_div_le_right #[u,v,y,q],p])
      if let some p ← quickLe u b (depth-1) then
        if let some q ← quickLe v y (depth-1) then
          return some (C ``Nat.le_trans #[a,u,b,C ``mul_div_le_left #[u,v,y,q],p])
    if let some p ← quickLe x b (depth-1) then
      return some (C ``Nat.le_trans #[a,x,b,C ``Nat.div_le_self #[x,y],p])
  if let some (x,y) := bin? a ``HMod.hMod then
    if let some p ← quickLe x b (depth-1) then
      return some (C ``Nat.le_trans #[a,x,b,C ``Nat.mod_le #[x,y],p])
  if let some (x,y) := bin? a ``HSub.hSub then
    if let some p ← quickLe x b (depth-1) then
      return some (C ``Nat.le_trans #[a,x,b,C ``Nat.sub_le #[x,y],p])
    if let some (u,v) := bin? b ``HSub.hSub then
      if let some p ← quickLe x u (depth-1) then
        if let some q ← quickLe v y (depth-1) then
          return some (C ``sub_both #[x,u,y,v,p,q])
  if let some (x,y) := bin? a ``HMul.hMul then
    if let some (u,v) := bin? b ``HMul.hMul then
      if let some p ← quickLe x u (depth-1) then
        if let some q ← quickLe y v (depth-1) then
          return some (C ``mul_both #[x,u,y,v,p,q])
      if let some p ← quickLe x v (depth-1) then
        if let some q ← quickLe y u (depth-1) then
          return some (C ``mul_cross #[x,v,y,u,p,q])
  if let some (x,y) := bin? b ``HAdd.hAdd then
    if let some p ← quickLe a x (depth-1) then
      return some (C ``Nat.le_trans #[a,x,b,p,C ``Nat.le_add_right #[x,y]])
    if let some p ← quickLe a y (depth-1) then
      return some (C ``Nat.le_trans #[a,y,b,p,C ``Nat.le_add_left #[y,x]])
  return none
end

/-- Products and quotients inside a term. -/
partial def nonlinear (e : Expr) (acc : ExprSet := {}) : ExprSet := Id.run do
  if e.hasLooseBVars then return acc
  let mut acc := acc
  if (bin? e ``HDiv.hDiv).isSome || (bin? e ``HMul.hMul).isSome then
    if acc.contains e then return acc
    acc := acc.insert e
  match e with
  | .app f a => return nonlinear a (nonlinear f acc)
  | .mdata _ a => return nonlinear a acc
  | _ => return acc

/-- Facts about the products and quotients that occur, for the linear solver. -/
def saturate (goal : Expr) : M (Array Expr) := do
  let mut terms : ExprSet := nonlinear goal
  for f in (← get).facts do terms := nonlinear (← inferType f) terms
  let mut out := #[]
  let mut products := #[]
  for e in terms.toArray do
    if let some (a,b) := bin? e ``HDiv.hDiv then
      if (lit? b).isNone then
        out := out.push (C ``div_floor #[a,b])
        let (l,p) ← lo b
        if 0 < l then out := out.push (C ``div_above #[a,b,C ``pos_of_lo #[b,L l,p,yes]])
      if let some (x,y) := bin? a ``HMul.hMul then
        if let some q ← quickLe x b then out := out.push (C ``mul_div_le_right #[x,y,b,q])
        if let some q ← quickLe y b then out := out.push (C ``mul_div_le_left #[x,y,b,q])
    if let some (a,b) := bin? e ``HMul.hMul then
      if (lit? a).isNone && (lit? b).isNone then products := products.push (e,a,b)
  if products.size ≤ 24 then
    for (e,a,b) in products do
      for (f,c,d) in products do
        unless e == f do
          if let some p ← quickLe a c 2 then
            if let some q ← quickLe b d 2 then out := out.push (C ``mul_both #[a,c,b,d,p,q])
      let (A,p) ← lo a; let (B,q) ← lo b
      if 0 < A && 0 < B then
        out := out.push (C ``mul_pos' #[a,b,C ``pos_of_lo #[a,L A,p,yes],C ``pos_of_lo #[b,L B,q,yes]])
  return out

/-- The heartbeats that are left here, if there is a limit. -/
def left? : MetaM (Option Nat) := do
  let c ← readThe Core.Context
  if c.maxHeartbeats = 0 then return none
  return some (c.maxHeartbeats - ((← IO.getNumHeartbeats) - c.initHeartbeats))

/-- Runs `k` with its own limit of heartbeats, in thousands, and with no more than what is left. Exceeding it is an
ordinary failure. -/
def limited {α : Type} (limit : Nat) (k : MetaM α) : MetaM (Option α) := do
  -- An attempt often consists of nothing but such parts, and nothing else would notice that its own effort is used up.
  Core.checkSystem "limited"
  let most := match ← left? with | some n => Nat.max 1 (min n (limit*1000)) | none => limit*1000
  let saved ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({· with maxHeartbeats := most}) (some <$> k))
    (fun e => do
      if e.isInterrupt then throw e
      if Verify.hence.core.steps.get (← getOptions) && !e.isRuntime then Verify.say m!"    a part ended: {e.toMessageData}"
      saved.restore
      return none)

/-- Terms that a linear solver treats as unknowns. With `whole` these include quotients and
remainders by a number. -/
partial def linearAtoms (e : Expr) (acc : ExprSet := {}) (whole := false) : ExprSet :=
  let linearAtoms := fun (e : Expr) (acc : ExprSet) => linearAtoms e acc whole
  if (lit? e).isSome then acc else
  let through := [``HAdd.hAdd,``HSub.hSub].findSome? (bin? e)
  let scaled := match bin? e ``HMul.hMul with
    | some (a,b) => if (lit? a).isSome || (lit? b).isSome then some (a,b) else none
    | none => none
  match through <|> scaled with
  | some (a,b) => linearAtoms b (linearAtoms a acc)
  | none =>
    let part := [``HDiv.hDiv,``HMod.hMod].findSome? fun f => (bin? e f).bind fun (a,b) =>
      if (lit? b).isSome then some a else none
    match part with
    | some a => if whole then acc.insert e else linearAtoms a acc
    | none =>
      match e with
      | .app (.app (.const ``EVM.flag _) p) _ => linearAtoms p acc
      | .app (.app (.app (.app (.app (.const ``ite _) _) c) _) a) b => linearAtoms b (linearAtoms a (linearAtoms c acc))
      | .app (.app (.const ``And _) a) b | .app (.app (.const ``Or _) a) b | .app (.app (.const ``Iff _) a) b =>
        linearAtoms b (linearAtoms a acc)
      | .app (.const ``Not _) a => linearAtoms a acc
      | .forallE _ a b _ => linearAtoms b (linearAtoms a acc)
      | _ =>
        match rel? e ``LE.le <|> rel? e ``LT.lt <|> eq? e with
        | some (a,b) => linearAtoms b (linearAtoms a acc)
        | none => acc.insert e

/-- The decision `d` of the proposition `p`, stated for the terms of `p`. A rewritten comparison keeps its old decision,
which is the same for the kernel, but its terms are not those that become variables. -/
private partial def decision (p d : Expr) : Expr :=
  match d.getAppFn, d.getAppNumArgs with
  | .const n _, 2 =>
    let ab := if n == ``Nat.decLt then rel? p ``LT.lt else if n == ``Nat.decLe then rel? p ``LE.le
      else if n == ``instDecidableEqNat || n == ``Nat.decEq then eq? p else none
    match ab, p, n with
    | some (a,b), _, _ => mkApp2 d.getAppFn a b
    | none, .app (.const ``Not _) q, ``instDecidableNot =>
      if d.appFn!.appArg! == q then mkApp2 d.getAppFn q (decision q d.appArg!) else d
    | none, _, _ => d
  | .const n _, 4 =>
    match p with
    | .app (.app (.const o _) a) b =>
      if o == ``And && n == ``instDecidableAnd || o == ``Or && n == ``instDecidableOr then
        mkAppN d.getAppFn #[a,b,decision a (d.getArg! 2),decision b (d.getArg! 3)]
      else d
    | _ => d
  | _, _ => d

private def decisions (e : Expr) : MetaM Expr := do
  -- Most facts have no decision, and a walk that rebuilds them costs more than the question they are part of.
  unless (e.find? fun e => e.isConstOf ``EVM.flag || e.isConstOf ``ite).isSome do return e
  Core.transform e (post := fun e => return .done <| match e with
    | .app (.app f@(.const ``EVM.flag _) p) d => mkApp2 f p (decision p d)
    | .app (.app (.app (.app f@(.app (.const ``ite _) _) p) d) a) b => mkApp4 f p (decision p d) a b
    | e => e)

/-- Replaces the unknowns of a linear problem by variables. The result is a statement about all
values of them, with the terms to apply it to. Without this the kernel may compare two products or
quotients by computing with them, which does not end for literals of this size. Local variables are
replaced too: a caller may later put a term in the place of one. -/
def generalized (goal : Expr) : MetaM (Expr × Array Expr) := do
  -- One fact after the other: many facts are a chain of implications that is deeper than a recursion may go.
  let mut facts := #[]
  let mut rest := goal
  while true do
    let .forallE n a b i := rest | break
    facts := facts.push (n,← decisions a,i)
    rest := b
  let goal := facts.foldr (fun (n,a,i) b => .forallE n a b i) (← decisions rest)
  let mut terms := #[]
  let mut vars : ExprMap Expr := {}
  for t in linearAtoms goal (whole := true) do
    unless t.hasLooseBVars do
      if (← whnfR (← inferType t)).isConstOf ``Nat then
        vars := vars.insert t (mkFVar (← mkFreshFVarId))
        terms := terms.push t
  let fvars := terms.map fun t => vars.getD t t
  let body := (goal.replace fun t => vars.get? t).abstract fvars
  return (terms.foldr (fun _ t => .forallE `v (mkConst ``Nat) t .default) body,terms)

/-- A choice between numbers, such as the unit of one of several coins. -/
private partial def ofNumbers (e : Expr) : Bool :=
  e.isAppOfArity ``ite 5 && [e.getArg! 3,e.getArg! 4].all fun e => (lit? e).isSome || ofNumbers e

/-- `f x (if p then a else b)` for numbers `a` and `b` is a choice as well, of two linear terms. -/
private def choice? (t : Expr) : Option (Expr × Expr) := do
  let f ← [``HMul.hMul,``HDiv.hDiv,``HMod.hMod].find? fun f => (bin? t f).isSome
  let (a,b) ← bin? t f
  let op := t.stripArgsN 2
  let left := f == ``HMul.hMul && ofNumbers a
  guard (left || ofNumbers b)
  let #[ty,p,i,x,y] := (if left then a else b).getAppArgs | none
  let at_ := fun e => if left then mkApp2 op e b else mkApp2 op a e
  let fn := .lam `x ty (if left then mkApp2 op (.bvar 0) b else mkApp2 op a (.bvar 0)) .default
  let proof := mkAppN (mkConst ``apply_ite [1,1]) #[ty,ty,fn,p,i,x,y]
  return (proof,mkApp3 (mkConst ``Eq [1]) ty t (mkApp5 (mkConst ``ite [1]) ty p i (at_ x) (at_ y)))

theorem upper_quotient (T D c : Nat) : T/(c*D) = T/D/c := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm]
theorem upper_quotient' (T D c : Nat) : T/(D*c) = T/D/c := by rw [Nat.div_div_eq_div_mul]

/-- What defines the quotients and remainders by a number in the given propositions, and those in
these facts in turn. A product or a quotient with a choice of numbers is a choice of those,
and a quotient by `c*D` is the upper part of the one by `D`, if both occur. -/
def quotientFacts (props : List Expr) : MetaM (Array (Expr × Expr)) := do
  let mut facts := #[]
  let mut todo := props
  let mut seen : ExprSet := {}
  while !todo.isEmpty do
    let p := todo.head!
    todo := todo.tail!
    for t in (linearAtoms p (whole := true)).toArray do
      if t.hasLooseBVars || seen.contains t then continue
      seen := seen.insert t
      if let some (f,q) := choice? t then
        facts := facts.push (← mkExpectedTypeHint f q,q)
        todo := q :: todo
        continue
      if let some (a,d) := bin? t ``HDiv.hDiv then
        if let some (u,v) := bin? d ``HMul.hMul then
          let part := if (lit? u).any (0 < ·) then some (v,u,``upper_quotient)
            else if (lit? v).any (0 < ·) then some (u,v,``upper_quotient') else none
          if let some (d,c,rule) := part then
            let q := mkNatDiv a d
            if props.any fun p => (p.find? (· == q)).isSome then
              let f := C rule #[a,d,c]
              let q ← inferType f
              facts := facts.push (f,q)
              todo := q :: todo
      let some (a,b) := bin? t ``HDiv.hDiv <|> bin? t ``HMod.hMod | continue
      let some k := lit? b | continue
      if k = 0 then continue
      let pos := C ``lit_lt #[L 0,b,yes]
      let more := if (bin? t ``HDiv.hDiv).isSome then [C ``div_floor #[a,b],C ``div_above #[a,b,pos]]
        else [C ``mod_parts #[a,b],C ``mod_below #[a,b,pos]]
      for f in more do
        let q ← inferType f
        facts := facts.push (f,q)
        todo := q :: todo
  return facts

/-- Proves `target` from `facts` by a statement about all values of the unknowns. A quotient by a
number is an unknown with two inequalities, since the kernel would compute with it. The solver gets
the goal with the variables and the facts introduced and no other hypotheses. -/
private def abstractly (name : Name) (facts : List Expr) (target : Expr) (solve : MVarId → MetaM Unit) : MetaM (Option Expr) := do
  let mut ctx ← getLCtx
  for d in ctx do
    if ← isFact d.type then ctx := ctx.erase d.fvarId
  let types ← facts.mapM fun f => do instantiateMVars (← inferType f)
  let more ← quotientFacts (target :: types)
  let facts := facts.toArray ++ more.map (·.1)
  let types := types.toArray ++ more.map (·.2)
  let (goal,terms) ← generalized (types.foldr (fun p t => .forallE `h p t .default) target)
  -- The same question of the same solver has the same answer.
  let question := mkApp (.const name []) goal
  let store ← Undecided.store
  if (← store.get).refused.contains question then return none
  -- What ends for lack of work can be proved with more of it, unless it had all that a question gets.
  let finished ← IO.mkRef ((← left?).all (20000*1000 ≤ ·))
  let r ← limited 20000 <| withLCtx ctx (← getLocalInstances) do
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let (_,m) ← g.mvarId!.introNP (terms.size + facts.size)
    m.withContext (try solve m catch e => finished.set true; throw e)
    instantiateMVars g
  if r.isNone && (← finished.get) then store.modify fun s => {s with refused := s.refused.insert question}
  return r.map fun p => mkAppN p (terms ++ facts)

/-- The integer solver of `grind`. It searches for a model, so it stops soon when there is one. -/
def lia? (facts : List Expr) (target : Expr) : MetaM (Option Expr) :=
  abstractly `lia facts target fun m => do
    let config : Grind.Config := {splits := 4, clean := false, verbose := false, ring := false, linarith := false, ac := false, ematch := 0, lookahead := false}
    let r ← Grind.main m (← Grind.mkParams config (← Grind.getLiaExtensions))
    if r.hasFailed then throwError "open"

/-- Runs `omega` on `goal` with the given proofs. The other facts of the context are not used: they
are in their original form there, and cost the solver far more than they tell it. -/
def omegaRaw? (facts : List Expr) (goal : Expr) : MetaM (Option Expr) :=
  abstractly `omega facts goal fun m => do
    let some m ← m.falseOrByContra | return
    m.withContext do
      let mut own := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          if ← isFact d.type then own := own.push d.toExpr
      Elab.Tactic.Omega.omega (← unchained own.toList) m

/-- A fact as a linear inequality `Σ cᵢ tᵢ ≤ k` over natural unknowns. Unknowns inside a quotient,
a remainder, a difference or a logical term are `mixed`: nothing is concluded about them. -/
structure Row where
  coeffs : ExprMap Int := {}
  mixed : ExprSet := {}
  bound : Int := 0
  equation : Bool := false

private partial def Row.term (r : Row) (e : Expr) (c : Int) : Row :=
  if let some n := lit? e then {r with bound := r.bound - c*n} else
  match bin? e ``HAdd.hAdd, bin? e ``HMul.hMul with
  | some (a,b), _ => (r.term a c).term b c
  | _, some (a,b) =>
    match lit? a, lit? b with
    | some n, _ => r.term b (c*n)
    | _, some n => r.term a (c*n)
    | _, _ => {r with coeffs := r.coeffs.insert e (r.coeffs.getD e 0 + c)}
  | _, _ =>
    let us := linearAtoms e
    if us.size = 1 && us.contains e then {r with coeffs := r.coeffs.insert e (r.coeffs.getD e 0 + c)}
    else {r with mixed := us.fold (·.insert ·) r.mixed}

private def Row.of (p : Expr) : Row :=
  if let some (a,b) := rel? p ``LE.le then (Row.term {} a 1).term b (-1)
  else if let some (a,b) := rel? p ``LT.lt then (Row.term {bound := -1} a 1).term b (-1)
  else if let some (a,b) := eq? p then (Row.term {equation := true} a 1).term b (-1)
  else {mixed := linearAtoms p}

/-- A linear combination of unknowns and a constant. -/
private structure Form where
  coeffs : ExprMap Int := {}
  const : Int := 0
deriving Inhabited

private def Form.add (f : Form) (c : Int) (g : Form) : Form :=
  let coeffs := g.coeffs.fold (init := f.coeffs) fun m t k =>
    let n := m.getD t 0 + c*k
    if n = 0 then m.erase t else m.insert t n
  {coeffs, const := f.const + c*g.const}

/-- One case of a proposition or of a term: comparisons, each with whether it is negated, equations and bounds. -/
private structure Case where
  props : List (Expr × Bool) := []
  equations : List Form := []
  bounds : List Form := []

/-- Collects the equations `f = 0` and the inequalities `0 ≤ f` that `omega` sees in a proposition,
and the choices between cases that it leaves for later. -/
private structure System where
  equations : Array Form := #[]
  bounds : Array Form := #[]
  seen : ExprSet := {}
  splits : List (List Case) := []

private def Form.atom (e : Expr) : Form := {coeffs := ({} : ExprMap Int).insert e 1}

private partial def Form.of (e : Expr) : StateM System Form := do
  if let some n := lit? e then return {const := n}
  if let some (a,b) := bin? e ``HAdd.hAdd then return (← Form.of a).add 1 (← Form.of b)
  if let some (a,b) := bin? e ``HMul.hMul then
    if let some n := lit? a then return ({} : Form).add n (← Form.of b)
    if let some n := lit? b then return ({} : Form).add n (← Form.of a)
  -- `omega` knows `V%k = V - k*(V/k)` and the two bounds of the quotient
  let quotient (V k : Expr) (K : Nat) : StateM System (Form × Form) := do
    let v ← Form.of V
    let q := mkNatDiv V k
    let rest := v.add (-K) {coeffs := ({} : ExprMap Int).insert q 1}
    unless (← get).seen.contains q do
      modify fun s => {s with
        seen := s.seen.insert q
        bounds := s.bounds ++ #[rest,({const := K-1} : Form).add (-1) rest]}
    return ({coeffs := ({} : ExprMap Int).insert q 1},rest)
  if let some (V,k) := bin? e ``HDiv.hDiv then
    if let some K := lit? k then if K > 0 then return (← quotient V k K).1
  if let some (V,k) := bin? e ``HMod.hMod then
    if let some K := lit? k then if K > 0 then return (← quotient V k K).2
  -- a difference and a conditional have a value in each of two cases
  if let some (a,b) := bin? e ``HSub.hSub then
    unless (← get).seen.contains e do
      modify fun s => {s with seen := s.seen.insert e}
      let gap := (← Form.of a).add (-1) (← Form.of b)
      let split : List Case := [{equations := [(Form.atom e).add (-1) gap], bounds := [gap]},
        {equations := [Form.atom e], bounds := [({const := -1} : Form).add (-1) gap]}]
      modify fun s => {s with splits := s.splits ++ [split]}
  if let .app (.app (.app (.app (.app (.const ``ite _) _) c) _) a) b := e then
    unless (← get).seen.contains e do
      modify fun s => {s with seen := s.seen.insert e}
      let (x,y) := (← Form.of a,← Form.of b)
      let split : List Case := [{props := [(c,false)], equations := [(Form.atom e).add (-1) x]},
        {props := [(c,true)], equations := [(Form.atom e).add (-1) y]}]
      modify fun s => {s with splits := s.splits ++ [split]}
  return Form.atom e

private partial def System.fact (p : Expr) (neg := false) : StateM System Unit := do
  let less (a b : Expr) (gap : Int) : StateM System Unit := do
    let f := ((← Form.of b).add (-1) (← Form.of a)).add 1 {const := -gap}
    modify fun s => {s with bounds := s.bounds.push f}
  let split (cases : List (List (Expr × Bool))) : StateM System Unit :=
    modify fun s => {s with splits := s.splits ++ [cases.map ({props := ·})]}
  if let some (a,b) := rel? p ``LE.le then if neg then less b a 1 else less a b 0
  else if let some (a,b) := rel? p ``LT.lt then if neg then less b a 0 else less a b 1
  else if let some (a,b) := eq? p then
    if neg then split [[(mkNatLT a b,false)],[(mkNatLT b a,false)]]
    else
      let f := (← Form.of a).add (-1) (← Form.of b)
      modify fun s => {s with equations := s.equations.push f}
  else match p with
    | .app (.const ``Not _) a => System.fact a !neg
    | .app (.app (.const ``And _) a) b =>
      if neg then split [[(a,true)],[(b,true)]] else System.fact a; System.fact b
    | .app (.app (.const ``Or _) a) b =>
      if neg then System.fact a true; System.fact b true else split [[(a,false)],[(b,false)]]
    | .app (.app (.const ``Iff _) a) b => split [[(a,false),(b,neg)],[(a,true),(b,!neg)]]
    | .forallE _ a b _ => unless b.hasLooseBVars do
      if neg then System.fact a; System.fact b true else split [[(a,true)],[(b,false)]]
    | _ => pure ()

/-- Whether `omega` needs many rounds for the equations. If no unknown has a unit coefficient, it
takes the least one and puts all unknowns into a new one, which divides the other coefficients by
about as much. So `3*x = 2^256*q` takes 128 rounds. The terms of the new unknowns are nested, and
Lean compares them without counting the work. No answer is a contradiction. -/
private def System.hard? (s : System) : Option Bool := Id.run do
  let content (f : Form) : Nat := f.coeffs.fold (fun g _ k => Nat.gcd g k.natAbs) 0
  let shrink (f : Form) (round : Int → Nat → Int) : Form :=
    let g := content f
    if g ≤ 1 then f else {coeffs := f.coeffs.map fun _ k => k / g, const := round f.const g}
  let mut eqs := s.equations
  let mut bounds := s.bounds
  let mut rounds := 0
  for _ in [0:2*(s.equations.size + s.bounds.size) + 16] do
    -- two bounds that meet are an equation
    let tight := bounds.map fun f => shrink f fun c g => c.fdiv g
    if tight.any fun f => f.coeffs.isEmpty && f.const < 0 then return none
    for i in [0:tight.size] do
      for j in [i+1:tight.size] do
        let f := tight[i]!
        if f.coeffs.size > 0 && f.coeffs.size = tight[j]!.coeffs.size then
          let sum := f.add 1 tight[j]!
          if sum.coeffs.isEmpty then
            if sum.const < 0 then return none
            if sum.const = 0 then eqs := eqs.push f
    if eqs.any fun f => if f.coeffs.isEmpty then f.const != 0 else f.const % content f != 0 then return none
    eqs := (eqs.map fun f => shrink f fun c g => c / g).filter (!·.coeffs.isEmpty)
    -- a bound can exclude the value that an equation gives to the same sum
    for e in eqs do
      for f in tight do
        if f.coeffs.size = e.coeffs.size then
          for sign in [1,-1] do
            let sum := f.add sign e
            if sum.coeffs.isEmpty && sum.const < 0 then return none
    if eqs.isEmpty then return some false
    let unit := eqs.findSome? fun f =>
      f.coeffs.fold (fun r t k => if k.natAbs = 1 then some (f,t,k) else r) none
    let some (f,t,k) := unit
      | rounds := rounds + 1
        if rounds > 8 then return some true
        let least (f : Form) : Nat := f.coeffs.fold (fun n _ k => if n = 0 then k.natAbs else min n k.natAbs) 0
        let f := eqs.foldl (fun f g => if least g < least f then g else f) eqs[0]!
        let m := least f + 1
        let rest := f.coeffs.fold (init := ({const := f.const.bmod m} : Form)) fun r t k => r.add (k.bmod m) (Form.atom t)
        eqs := eqs.push (rest.add (-m) (Form.atom (.bvar rounds)))
        continue
    let use (g : Form) : Form := g.add (-(k * g.coeffs.getD t 0)) f
    eqs := eqs.map use
    bounds := bounds.map use
  return some false

/-- Whether `omega` meets such an equation in one of the cases that it distinguishes. The state
is the number of cases that may still be looked at. With more than these it is hard as well. -/
private partial def System.hard (s : System) : StateM Nat Bool := do
  if (← get) = 0 then return true
  modify (· - 1)
  match s.hard? with
  | none => return false
  | some true => return true
  | some false =>
    let split :: rest := s.splits | return false
    split.anyM fun c =>
      let s := {s with
        splits := rest
        equations := s.equations ++ c.equations.toArray
        bounds := s.bounds ++ c.bounds.toArray}
      ((c.props.forM fun (p,neg) => System.fact p neg).run s).2.hard

/-- Whether `omega` should be tried. Its time grows with the number of cases (differences,
disjunctions, inequations), and it does not end in practice with two large moduli. -/
def easy (facts : List Expr) (goal : Expr) : MetaM Bool := do
  if facts.length > 40 then return false
  -- Elimination combines the facts that relate unknowns, and with long coefficients it does not end.
  let types ← facts.mapM fun f => do instantiateMVars (← inferType f)
  let links := types.filter fun p => let r := Row.of p; r.coeffs.size + r.mixed.size > 1
  if links.length > 6 then return false
  let mut seen : ExprSet := {}
  let mut n := 0
  let mut moduli : List Nat := []
  for f in goal :: types do
    let mut todo := [f]
    while !todo.isEmpty do
      let e := todo.head!
      todo := todo.tail!
      if seen.contains e then continue
      seen := seen.insert e
      match e with
      | .app f a =>
        if (bin? e ``HSub.hSub).isSome || (eq? e).isNone && e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 ||
            (e.not?.bind eq?).isSome then n := n+1
        if let some k := (bin? e ``HMod.hMod <|> bin? e ``HDiv.hDiv).bind (lit? ·.2) then
          if k ≥ 2^64 && !moduli.contains k then
            -- Powers of two divide each other.
            if k != 2^k.log2 && !moduli.isEmpty || moduli.any (fun m => m != 2^m.log2) then n := n+9
            moduli := k :: moduli
        todo := f :: a :: todo
      | .forallE _ d b _ => n := n+1; todo := d :: b :: todo
      | _ => pure ()
    if n > 8 then return false
  -- This one goes through the cases, so it comes last.
  return !(((types.forM (System.fact ·)) *> System.fact goal true).run {}).2.hard.run' 60

/-- Whether a proposition compares numbers somewhere under its connectives. -/
partial def numeric (p : Expr) : Bool :=
  match p with
  | .app (.app (.const ``And _) a) b | .app (.app (.const ``Or _) a) b
  | .app (.app (.const ``Iff _) a) b => numeric a || numeric b
  | .app (.const ``Not _) a => numeric a
  | .forallE _ a b _ => !b.hasLooseBVars && (numeric a || numeric b)
  | _ => p.isConstOf ``False || (rel? p ``LE.le <|> rel? p ``LT.lt <|> eq? p).isSome

/-- Asks Z3 whether `goal` follows from the given proofs. -/
def z3? (facts : List Expr) (goal : Expr) : MetaM (Solver.Answer × Option Expr) := do
  let types ← facts.mapM fun f => do instantiateMVars (← inferType f)
  -- quotients and remainders become unknowns, so what defines them has to come along
  let more ← quotientFacts (goal :: types)
  let facts := facts.toArray ++ more.map (·.1)
  let types := types.toArray ++ more.map (·.2)
  let (statement,terms) ← generalized (types.foldr (fun p t => .forallE `h p t .default) goal)
  let (answer,proof) ← Solver.decide statement
  return (answer,proof.map fun p => mkAppN p (terms ++ facts))

/-- Runs a linear solver on `goal` with the given proofs. Z3 answers first, and values that
contradict the goal end the search. Without an answer, `omega` is faster on small problems, but
its time has no limit and grows quickly with the number of cases. -/
def omega? (facts : List Expr) (goal : Expr) : MetaM (Option Expr) := do
  -- Other facts cost much and tell nothing: a solver may even unfold them.
  let facts ← facts.filterM fun f => return numeric (← instantiateMVars (← inferType f))
  match ← Verify.stageOf (do return m!"z3 {facts.length}") <| z3? facts goal with
  | (.proved,p) => return p
  | (.refuted,_) => return none
  | (.unknown,_) => if ← Verify.stage "easy" <| easy facts goal then Verify.stageOf (do return m!"omega {facts.length}") <| omegaRaw? facts goal else Verify.stageOf (do return m!"lia {facts.length}") <| lia? facts goal






























/-- Drops facts that cannot take part in a contradiction. There every unknown has to cancel: one on
the greater side of a fact needs another fact with it on the smaller side, while one on the smaller
side also cancels with `0 ≤ t`, which leaves the fact without it. -/
def pruned (types : Array Expr) : Array Nat := Id.run do
  let mut rows := #[]
  let mut seen : ExprSet := {}
  for h : i in [0:types.size] do
    unless seen.contains types[i] do
      seen := seen.insert types[i]
      rows := rows.push (i,Row.of types[i])
  for _ in [0:20] do
    -- How many facts have an unknown on the smaller side, and how many on the greater one.
    let mut low : ExprMap Nat := {}
    let mut high : ExprMap Nat := {}
    for (_,r) in rows do
      for t in r.mixed do
        low := low.insert t (low.getD t 0 + 2); high := high.insert t (high.getD t 0 + 2)
      for (t,c) in r.coeffs do
        unless r.mixed.contains t do
          if r.equation || c > 0 then low := low.insert t (low.getD t 0 + 1)
          if r.equation || c < 0 then high := high.insert t (high.getD t 0 + 1)
    let mut next := #[]
    for (f,r) in rows do
      if !r.mixed.isEmpty then next := next.push (f,r); continue
      let others (m : ExprMap Nat) (t : Expr) (own : Bool) := m.getD t 0 > if own then 1 else 0
      let mut useful := !r.equation || r.coeffs.any fun _ c => c != 0
      let mut rest := 0
      for (t,c) in r.coeffs do
        if c = 0 then continue
        if r.equation then
          if others low t true || others high t true then rest := rest+1 else useful := false
        else if c < 0 then
          if others low t false then rest := rest+1 else useful := false
        else if others high t false then rest := rest+1
      if useful && (rest > 0 || r.bound < 0 || r.equation) then next := next.push (f,r)
    if next.size = rows.size then break
    rows := next
  return rows.map (·.1)

def prune (facts : Array Expr) : MetaM (Array Expr) := do
  return (pruned (← facts.mapM fun f => do instantiateMVars (← inferType f))).map (facts[·]!)

/-- Whether a solver finds values that satisfy all of these statements. Then they have no contradiction, and
nothing has to be proved about them. -/
def satisfied (types : Array Expr) : MetaM Bool := do
  -- the newest fact of a branch may still stand for its statement, and must not be passed over
  let types := (← types.mapM fun t => instantiateMVars t).toList.filter numeric
  let more ← quotientFacts types
  let (statement,_) ← generalized ((types ++ more.toList.map (·.2)).foldr (fun p t => .forallE `h p t .default) (mkConst ``False))
  return (← Solver.answer statement) == .refuted

/-- The facts that share linearAtoms with the goal, directly or through other facts. -/
def connected (facts : Array Expr) (goal : Expr) : MetaM (Array Expr) := do
  let mut rest ← facts.mapM fun f => do return (f,linearAtoms (← instantiateMVars (← inferType f)))
  let mut have_ := linearAtoms goal
  let mut out := #[]
  let mut more := true
  while more do
    more := false
    let mut next := #[]
    for (f,us) in rest do
      if us.any have_.contains then
        out := out.push f
        have_ := us.fold (·.insert ·) have_
        more := true
      else next := next.push (f,us)
    rest := next
  return out

/-- Some values satisfy all facts and not this condition, so it has no proof. -/
def falsified (e : Expr) (look := false) : M Bool :=
  (if look then Verify.stage "values against a condition" else id) do
  let s ← get
  let some p := s.problem | return false
  let some c ← p.compile e | return false
  if s.models.any (!c.run ·) then return true
  if !look || s.unbroken.contains e then return false
  -- A path whose values are determined has none to find, and a search costs more than several attempts at a
  -- proof. After each one in vain twice as many conditions go without.
  if 0 < s.pause then
    modify fun s => {s with pause := s.pause-1}
    return false
  -- The unknowns are raised from a few of the choices: the others mostly lead to the same place.
  let n := s.models.size
  let starts := if n ≤ 3 then s.models else #[0,n/2,n-1].filterMap (s.models[·]?)
  let (found,p) := p.escape c starts
  let found := match found with
    | some ρ => #[ρ]
    | none => (p.add ⟨c.uses,fun ρ => !c.run ρ⟩).models 1 12 1000 (quick := true)
  modify fun s => {s with
    models := s.models ++ found, problem := some p
    unbroken := if found.isEmpty then s.unbroken.insert e else s.unbroken
    barren := if found.isEmpty then s.barren+1 else 0
    pause := if found.isEmpty then 2^(min s.barren 6) - 1 else 0}
  return !found.isEmpty

/-- Linear arithmetic from the facts. Values that satisfy them and not the goal end the search before it begins. -/
def linear (goal : Expr) (extra : Array Expr := #[]) : M (Option Expr) := do
  if ← falsified goal then return none
  Verify.stageOf (return m!"linear {← Verify.brief goal}") do
    omega? (← connected ((← get).facts ++ extra) goal).toList goal

/-- The condition or its negation, with a proof, if it follows from the linear facts. Values that satisfy it
and values that do not show at once that neither does. -/
def decided? (p : Expr) : M (Option (Expr × Expr)) := do
  for q in [p,mkNot p] do
    if let some h ← linear q then return some (q,h)
  return none

/-- A new unknown. The models stay: nothing is known about it yet. -/
def extend (x : Expr) : M Unit := do
  if let some p := (← get).problem then
    modify fun s => {s with problem := some (p.extend x)}

/-- Keeps the models of an assumption. If none is left, no others are looked for, although most of these
assumptions have some: a path makes hundreds of them, new runs hardly ever succeed, and with values that were
changed until they fit a path took longer than without any. `before` then has the last values, for `unlikely`.
Facts that follow from what is known need no such step. -/
def restrict (e : Expr) : M Unit := Verify.stage "values for an assumption" do
  let s ← get
  let some p := s.problem | return
  match ← p.compile e with
  | none => modify fun s => {s with problem := none, models := #[]}
  | some c =>
    let p := p.add c
    let left := p.keep c s.models
    let before := if !left.isEmpty then #[] else if s.models.isEmpty then s.before else s.models
    modify fun s => {s with problem := some p, models := left, before}

/-- No choice of values satisfies the assumptions, but the condition was false before the last of
them. It holds now only if that one says so, and a long search for another reason is wasted. -/
def unlikely (e : Expr) : M Bool := do
  let s ← get
  if !s.models.isEmpty || s.before.isEmpty then return false
  let some p := s.problem | return false
  let some c ← p.compile e | return false
  return s.before.any (!c.run ·)

/-- Answers of the solver after a new fact. Proofs stay. An open question stays open if the fact
only defines a variable that the question does not have. -/
def State.afterFact (s : State) (p : Expr) (seen : FVarId → Bool) : State :=
  let new := match eq? p with
    | some (.fvar v,t) => if seen v || t.containsFVar v then none else some v
    | _ => none
  {s with asked := s.asked.filter fun q r => r.isSome || new.any fun v => !q.containsFVar v}

/-- Answers for a part of a term under an assumption: open questions about other linearAtoms stay. -/
def State.afterAssumption (s : State) (p : Expr) : State :=
  let us := linearAtoms p
  {s with asked := s.asked.filter fun q r => r.isSome || !(linearAtoms q).any us.contains}

/-- Answers without some fact: what was open stays open. -/
def State.withoutProofs (s : State) : State := {s with asked := s.asked.filter fun _ r => r.isNone}

end Hence.Core.Tactic
