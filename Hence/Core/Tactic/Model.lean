import Hence.Core.Tactic.Ordered
import Hence.Core.Math.Cut
import Hence.Core.Math.Power
import Hence.Core.Math.Division
import Hence.Core.Math.Quadratic
import Hence.Core.Math.Root
import Hence.Core.Tactic.Word
import Hence.Core.Tactic.Clear

/-!
Evaluation of conditions. Concrete values that satisfy all facts decide quickly that a question has
no proof, and they are the counterexamples in reports. Nothing here takes part in a proof.
-/
namespace Hence.Core.Tactic
open Lean Meta

def lit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .const ``EVM.modulus _ => some EVM.modulus
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

/-- Adds a proved fact to the context. The proof gets a `have` there: a chain of `assert` and `intro`
is put together by copying every proof into all that follows. -/
def haveFact (g : MVarId) (name : Name) (p pf : Expr) : MetaM (FVarId × MVarId) := g.withContext do
  withLocalDeclD name p fun x => do
    let new ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    let body ← mkLambdaFVars #[x] new
    g.assign (.letE name p pf body.bindingBody! true)
    return (x.fvarId!,new.mvarId!)

/-- The invariants of loops that a general theorem explains, with the number of their arguments. -/
def loopLaws : List (Name × Nat) := [(``Math.Octave.Inv,4),(``Math.Halving.Inv,4),(``Math.Power.Inv,4),(``Math.Power.Capped,6),
  (``Math.Division.Inv,4)]

def isLoopLaw (e : Expr) : Bool := loopLaws.any fun (n,k) => e.isAppOfArity n k

/-- Whether something in `e` belongs to such a loop. -/
def aboutLoop (e : Expr) : Bool :=
  (e.find? fun e => e.isConstOf ``Math.Top || loopLaws.any (e.isConstOf ·.1)).isSome

/-- Binary operation on `Nat`, by the name of its overloaded function. -/
def bin? (e : Expr) (f : Name) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.app (.app (.app (.app (.const g _) t) _) _) _) a) b =>
    if g == f && t.isConstOf ``Nat then some (a,b) else none
  | _ => none

/-- `(x,k)` for `x*(x*..)` with `k ≥ 1` further factors, the form of a power in a normalized polynomial. -/
partial def chain? (e : Expr) : Option (Expr × Nat) := do
  let (x,y) ← bin? e ``HMul.hMul
  if x == y then return (x,1)
  let (z,k) ← chain? y
  if z == x then return (x,k+1) else none

def rel? (e : Expr) (f : Name) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.app (.app (.const g _) t) _) a) b =>
    if g == f && t.isConstOf ``Nat then some (a,b) else none
  | _ => none

def eq? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.app (.const ``Eq _) t) a) b => if t.isConstOf ``Nat then some (a,b) else none
  | _ => none

/-- The facts `v = t` that define a variable, by their places. A word that the code compares with a number
has two equations, in any order: its operation is the definition, and the number says something about
the word. Only a variable without an operation is defined by a number or by another variable. -/
def definitions (facts : Array Expr) : VarMap Nat := Id.run do
  let mut out : VarMap Nat := {}
  let mut given : VarSet := {}
  for h : i in [0:facts.size] do
    let some (.fvar v,t) := eq? facts[i] | continue
    if t.containsFVar v then continue
    let plain := (lit? t).isSome || t.isFVar
    if !out.contains v || given.contains v && !plain then
      out := out.insert v i
      given := if plain then given.insert v else given.erase v
  return out

/-- A sum of variables with constant factors. -/
private partial def sumOfWords (e : Expr) : Bool :=
  if e.isFVar || (lit? e).isSome then true
  else if let some (a,b) := bin? e ``HAdd.hAdd then sumOfWords a && sumOfWords b
  else if let some (a,b) := bin? e ``HMul.hMul then (a.isFVar && (lit? b).isSome) || ((lit? a).isSome && b.isFVar)
  else false

/-- Equations `a + b * 2^256 = t` for the words of a number that the code computes as a whole, by their places and
with the words that they define. None of the words has an operation of its own. A test may have given one of them a
number, such as an upper word that has to be zero, and the equation still defines the others. -/
def wholes (facts : Array Expr) : Array (Nat × Array FVarId) := Id.run do
  let own := definitions facts
  let computed (v : FVarId) := (own.get? v).any fun k => (eq? facts[k]!).all fun (_,t) => (lit? t).isNone
  let mut out := #[]
  for h : i in [0:facts.size] do
    let some (a,t) := eq? facts[i] | continue
    unless sumOfWords a do continue
    let words := (collectFVars {} a).fvarIds
    if words.size < 2 || words.any fun v => computed v || t.containsFVar v then continue
    let open_ := words.filter (!own.contains ·)
    unless open_.isEmpty do out := out.push (i,open_)
  return out

/-- Subterms with a given head. -/
partial def heads (test : Expr → Bool) (e : Expr) (acc : ExprSet := {}) : ExprSet := Id.run do
  if e.hasLooseBVars then return acc
  let acc := if test e then acc.insert e else acc
  match e with
  | .app f a => return heads test a (heads test f acc)
  | .mdata _ a => return heads test a acc
  | _ => return acc

namespace Refute

abbrev Env := Array Nat

/-- A compiled term or condition with the unknowns it reads. -/
structure Code (α : Type) where
  uses : Array Nat := #[]
  run : Env → α
  deriving Inhabited

structure Ctx where
  atoms : Array Expr := #[]
  /-- A quantified fact was only tested on samples. -/
  sampled : Bool := false
  /-- A fact was dropped or tested loosely: values that pass need not satisfy it. -/
  loose : Bool := false
  /-- The dropped facts about numbers. -/
  dropped : Array Expr := #[]
  /-- A fact about all numbers was tested on some of them. Unlike `sampled` this leaves out facts that were
  dropped because they say nothing about numbers. -/
  guessed : Bool := false
  /-- What must hold for a value to be the exact one. Other choices show nothing. -/
  needs : Array (Code Bool) := #[]

abbrev B := StateT Ctx MetaM

private def union (a b : Array Nat) : Array Nat := b.foldl (fun a i => if a.contains i then a else a.push i) a

private def map₂ {α β γ : Type} (f : α → β → γ) (a : Code α) (b : Code β) : Code γ :=
  ⟨union a.uses b.uses,fun ρ => f (a.run ρ) (b.run ρ)⟩

/-- Slots from `frame` on hold bound variables. -/
def frame : Nat := 400

private def small (w : Nat) : List Nat :=
  [0,1,2,3,4,5,7,8,10,16,17,w-2,w-1,w+1,w+2,2*w,2*w+1,w/2,2^64,2^128,2^256-1]

/-- Growth of numbers is limited. A number beyond the limit stays large, so that comparisons with
words keep their truth. -/
private def pow (a b : Nat) : Nat := if a.log2*b > 8192 then 2^8192 else a^b

/-- The value of `Math.steps`, if so many rounds are enough. -/
private def rounds (g : Nat → Nat) (e : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if e = 0 then some 0 else (rounds g (min (g e) (e-1)) n).map (·+1)

/-- The value of `Math.Babylon.floor`, whose own definition counts down from the number. -/
private def rootOf (n : Nat) : Nat := Id.run do
  let mut x := 2^(n.log2/2+1)
  let mut y := (x+n/x)/2
  while y < x do
    x := y
    y := (x+n/x)/2
  return x

/-- The value counts only where `c` holds. Below a quantifier `c` cannot be tested once and for all, so there
the result is a guess. -/
private def need (c : Code Bool) (bound : List (FVarId × Nat)) : B Unit :=
  modify fun s => if bound.isEmpty then {s with needs := s.needs.push c} else {s with sampled := true, guessed := true}

/-- `c`, or something that `c` needs does not hold. -/
private def guarded (c : Code Bool) (needs : Array (Code Bool)) : Code Bool :=
  if needs.isEmpty then c else
    ⟨needs.foldl (fun u n => union u n.uses) c.uses,fun ρ => c.run ρ || !needs.all (·.run ρ)⟩

mutual
partial def term (e : Expr) (bound : List (FVarId × Nat)) (fuel : Nat) : B (Code Nat) := do
  let e := e.consumeMData
  if let some n := lit? e then return ⟨#[],fun _ => n⟩
  if let .fvar x := e then
    if let some i := bound.lookup x then return ⟨#[],fun ρ => ρ.getD i 0⟩
    if let some v ← x.getValue? then if fuel > 0 then return ← term v bound (fuel-1)
  for (n,f) in ([(``HAdd.hAdd,(·+·)),(``HSub.hSub,(·-·)),(``HMul.hMul,(·*·)),(``HDiv.hDiv,(·/·)),
      (``HMod.hMod,(·%·)),(``HPow.hPow,pow),(``HAnd.hAnd,(·&&&·)),(``HOr.hOr,(·|||·)),
      (``HXor.hXor,(·^^^·)),(``HShiftRight.hShiftRight,(·>>>·)),
      (``HShiftLeft.hShiftLeft,fun a b => if a = 0 then 0 else if b > 8192 then 2^8192 else a <<< b)] : List (Name × (Nat → Nat → Nat))) do
    if let some (a,b) := bin? e n then return map₂ f (← term a bound fuel) (← term b bound fuel)
  match e with
  | .app (.const ``Nat.log2 _) a => let a ← term a bound fuel; return ⟨a.uses,fun ρ => (a.run ρ).log2⟩
  | .app (.const ``Math.Babylon.floor _) a => let a ← term a bound fuel; return ⟨a.uses,fun ρ => rootOf (a.run ρ)⟩
  -- The rank of a solver by Newton's method. The solutions of a convex constraint that holds at 0 are the
  -- numbers up to the greatest one, so that one is found by halving.
  | .app (.app (.const ``Math.Convex.root _) f) hi =>
    let hi ← term hi bound fuel
    let i := frame + bound.length
    let c ← withLocalDeclD `z (mkConst ``Nat) fun z =>
      prop (mkApp2 (.const ``Math.Convex.Below []) f z) ((z.fvarId!,i) :: bound) fuel
    need ⟨c.uses,fun ρ => c.run (put ρ i 0)⟩ bound
    return ⟨union hi.uses c.uses,fun ρ => Id.run do
      let mut lo := 0
      let mut hi := hi.run ρ + 1
      while hi-lo > 1 do
        let m := (lo+hi)/2
        if c.run (put ρ i m) then lo := m else hi := m
      return lo⟩
  | .app (.app (.const ``Math.steps _) (.app (.app (.app (.app (.const ``Math.shrink _) k) K) W) L)) e =>
    let k ← term k bound fuel; let K ← term K bound fuel; let W ← term W bound fuel
    let L ← term L bound fuel; let e ← term e bound fuel
    let count := fun ρ => rounds (Math.shrink (k.run ρ) (K.run ρ) (W.run ρ) (L.run ρ)) (e.run ρ) 4096
    let uses := union (union (union k.uses K.uses) (union W.uses L.uses)) e.uses
    need ⟨uses,fun ρ => (count ρ).isSome⟩ bound
    return ⟨uses,fun ρ => (count ρ).getD 0⟩
  | .app (.app (.const ``EVM.flag _) p) _ =>
    let p ← prop p bound fuel
    return ⟨p.uses,fun ρ => if p.run ρ then 1 else 0⟩
  | .app (.app (.app (.app (.app (.const ``ite _) _) c) _) a) b =>
    let c ← prop c bound fuel; let a ← term a bound fuel; let b ← term b bound fuel
    return ⟨union c.uses (union a.uses b.uses),fun ρ => if c.run ρ then a.run ρ else b.run ρ⟩
  | .app (.app (.app (.app (.const ``Min.min _) _) _) a) b =>
    return map₂ min (← term a bound fuel) (← term b bound fuel)
  | .app (.app (.app (.app (.const ``Max.max _) _) _) a) b =>
    return map₂ max (← term a bound fuel) (← term b bound fuel)
  | _ =>
    if fuel > 0 then
      if let some e' ← delta e then return ← term e' bound (fuel-1)
    if bound.any fun (x,_) => e.containsFVar x then
      throwError "not executable: {e}"
    -- A defined function of unknown numbers is not free to take any value.
    if e.getAppFn.isConst then
      for d in ← getLCtx do
        if e.containsFVar d.fvarId then
          if d.type.isConstOf ``Nat then throwError "not executable: {e}"
    let s ← get
    let i ← match s.atoms.findIdx? (· == e) with
      | some i => pure i
      | none => set {s with atoms := s.atoms.push e}; pure s.atoms.size
    return ⟨#[i],fun ρ => ρ.getD i 0⟩

partial def prop (e : Expr) (bound : List (FVarId × Nat)) (fuel : Nat) : B (Code Bool) := do
  let e := e.consumeMData
  let nat (a b : Expr) (f : Nat → Nat → Bool) : B (Code Bool) :=
    return map₂ f (← term a bound fuel) (← term b bound fuel)
  if let some (a,b) := rel? e ``LE.le then return ← nat a b (fun a b => decide (a ≤ b))
  if let some (a,b) := rel? e ``LT.lt then return ← nat a b (fun a b => decide (a < b))
  if let some (a,b) := rel? e ``GE.ge then return ← nat a b (fun a b => decide (b ≤ a))
  if let some (a,b) := rel? e ``GT.gt then return ← nat a b (fun a b => decide (b < a))
  if let some (a,b) := eq? e then return ← nat a b (· == ·)
  match e with
  | .const ``True _ => return ⟨#[],fun _ => true⟩
  | .const ``False _ => return ⟨#[],fun _ => false⟩
  | .app (.app (.const ``And _) a) b => return map₂ (· && ·) (← prop a bound fuel) (← prop b bound fuel)
  | .app (.app (.const ``Or _) a) b => return map₂ (· || ·) (← prop a bound fuel) (← prop b bound fuel)
  | .app (.app (.const ``Iff _) a) b => return map₂ (· == ·) (← prop a bound fuel) (← prop b bound fuel)
  | .app (.app (.app (.const ``Ne _) t) a) b =>
    if t.isConstOf ``Nat then nat a b (· != ·) else throwError "not executable: {e}"
  | .app (.const ``Not _) a => let a ← prop a bound fuel; return ⟨a.uses,fun ρ => !a.run ρ⟩
  | .app (.app (.const ``Math.IsMax _) P) x => best P x (fun z w => z ≤ w)
  | .app (.app (.const ``Math.IsMin _) P) x => best P x (fun z w => w ≤ z)
  | .app (.app (.const ``Math.Top _) P) x => do
    -- The conditions of loops hold up to some number.
    let w ← term x bound fuel
    let i := frame + bound.length
    let c ← withLocalDeclD `z (mkConst ``Nat) fun z =>
      prop (P.beta #[z]) ((z.fvarId!,i) :: bound) fuel
    return ⟨union w.uses c.uses,fun ρ =>
      let w := w.run ρ
      [w+1,w+2,2*w+2,2^256].all fun z => z ≤ w || !c.run (put ρ i z)⟩
  | .forallE n t b bi =>
    if ← isProp t then
      let a ← prop t bound fuel; let b ← prop (b.instantiate1 (mkConst ``True.intro)) bound fuel
      return map₂ (fun a b => !a || b) a b
    unless t.isConstOf ``Nat do throwError "not executable: {e}"
    let i := frame + bound.length
    let c ← withLocalDecl n bi t fun x => prop (b.instantiate1 x) ((x.fvarId!,i) :: bound) fuel
    modify ({· with sampled := true, loose := true, guessed := true})
    return ⟨c.uses,fun ρ => (small (ρ.getD 0 0)).all fun z => c.run (put ρ i z)⟩
  | _ =>
    if fuel > 0 then
      if let some e' ← delta e then return ← prop e' bound (fuel-1)
    throwError "not executable: {e}"
where
  best (P x : Expr) (order : Nat → Nat → Bool) : B (Code Bool) := do
    let w ← term x bound fuel
    let i := frame + bound.length
    let c ← withLocalDeclD `z (mkConst ``Nat) fun z =>
      prop (P.beta #[z]) ((z.fvarId!,i) :: bound) fuel
    modify ({· with sampled := true, guessed := true})
    return ⟨union w.uses c.uses,fun ρ =>
      let w := w.run ρ
      c.run (put ρ i w) && (small w).all fun z => !c.run (put ρ i z) || order z w⟩

partial def put (ρ : Env) (i z : Nat) : Env :=
  let ρ := if ρ.size ≤ i then ρ ++ Array.replicate (i+1-ρ.size) 0 else ρ
  ρ.set! i z

partial def delta (e : Expr) : MetaM (Option Expr) := do
  try
    let e' ← whnfCore e
    if e' != e then return some e'
    let some e' ← unfoldDefinition? e | return none
    return some e'.headBeta
  catch _ => return none
end

/-- The parts of a fact, so that each is tested as soon as its unknowns have values. -/
partial def conjuncts (e : Expr) (fuel : Nat := 20) : MetaM (List Expr) := do
  match e.consumeMData with
  | .app (.app (.const ``And _) a) b => return (← conjuncts a fuel) ++ (← conjuncts b fuel)
  | e =>
    if fuel = 0 || !isLoopLaw e then return [e]
    match ← delta e with
    | some e' => conjuncts e' (fuel-1)
    | none => return [e]

/-- How an unknown gets its value. -/
inductive Source where
  | free
  | value (c : Code Nat)
  | best (max : Bool) (slot : Nat) (c : Code Bool)
  deriving Inhabited

def Source.uses : Source → Array Nat
  | .free => #[]
  | .value c => c.uses
  | .best _ _ c => c.uses

/-- Boundary of a monotone condition by doubling and halving. A sum that wraps changes its truth
once among the words and again above them, so `top` can be 256. The condition gives back the values that it was
given: hundreds of numbers are tried, and all are written to the same place of one array. A copy of the array for each
takes longer than the condition itself. -/
@[specialize] def boundaryIn (p : Env → Nat → Bool × Env) (ρ : Env) (top : Nat := 300) : Option Nat := Id.run do
  let (first,ρ₁) := p ρ 0
  let mut ρ := ρ₁
  let (last,ρ₁) := p ρ (if top = 256 then 2^256-1 else 2^top)
  ρ := ρ₁
  if last == first then return none
  -- First the power of two below the boundary, then the bits after it.
  let mut a := 0
  let mut b := top
  let (one,ρ₁) := p ρ 1
  ρ := ρ₁
  if one != first then return some 0
  while b-a > 1 do
    let m := (a+b)/2
    let (same,ρ₁) := p ρ (2^m)
    ρ := ρ₁
    if same == first then a := m else b := m
  let mut lo := 2^a
  let mut hi := if b = 256 && top = 256 then 2^256-1 else 2^b
  while hi-lo > 1 do
    let mid := (lo+hi)/2
    let (same,ρ₁) := p ρ mid
    ρ := ρ₁
    if same == first then lo := mid else hi := mid
  return some lo

/-- The boundary of a condition in the unknown `i`. -/
def boundary (c : Env → Bool) (ρ : Env) (i : Nat) (top : Nat := 300) : Option Nat :=
  boundaryIn (fun ρ z => let ρ := put ρ i z; (c ρ,ρ)) ρ top

def Source.pick (s : Source) (ρ : Env) : Option Nat :=
  match s with
  | .free => none
  | .value c => some (c.run ρ)
  | .best max slot c =>
    let zero := c.run (put ρ slot 0)
    if max then if zero then boundary c.run ρ slot else none
    else if zero then some 0 else (boundary c.run ρ slot).map (·+1)

structure Problem where
  atoms : Array Expr
  sources : Array Source
  /-- Unknowns in the order in which they get values. -/
  order : Array Nat
  /-- Conditions to test after each unknown. -/
  tests : Array (Array (Code Bool))
  /-- An equation `a = b` holds at single places, so `a ≤ b` leads to them. -/
  slopes : Array (Array (Code Bool))
  /-- A condition on several unknowns also limits the earlier ones, with 0 for those that have no
  value yet. -/
  limits : Array (Array (Code Bool))
  /-- Unknowns that a solver has found from others. -/
  derived : Array Nat := #[]
  /-- The constraint of the solver for such an unknown. It changes at the solution. -/
  leads : Array (Nat × Code Bool) := #[]
  /-- Unknowns that a fact only bounds from below by the last number of a condition, see `released`. -/
  bounded : Array Nat := #[]
  goal : Code Bool
  pools : Array (Array Nat)
  sampled : Bool
  loose : Bool
  dropped : Array Expr := #[]
  /-- The facts themselves, for a report. -/
  facts : Array (Expr × Code Bool) := #[]
  guessed : Bool := false
  /-- Places in the order, in groups that no condition connects. The largest group comes first. -/
  groups : Array (Array Nat) := #[]
  /-- The tests once more, each with the number of its fact and its place. What holds of all facts has the
  number behind the last one. -/
  placed : Array (Nat × Nat × Code Bool) := #[]
  /-- What `raise` has found for a choice and an unknown. Many comparisons in a row ask for the same. It holds for
  these sources, tests and this goal, so whoever changes one of them has to forget it. -/
  peaks : Ordered.Map (UInt64 × Nat) (Env × Option Env) := {}

/-- Finds the groups again. Values for one group say nothing about another, so each is found alone. -/
def Problem.regroup (p : Problem) : Problem := Id.run do
  let mut at_ : Array (Option Nat) := Array.replicate p.atoms.size none
  for k in [0:p.order.size] do at_ := at_.set! p.order[k]! (some k)
  let mut label := Array.range p.order.size
  let mut links := #[p.goal.uses]
  for k in [0:p.order.size] do
    let i := p.order[k]!
    links := links.push (p.sources[i]!.uses.push i)
    for c in p.tests[k]! ++ p.slopes[k]! do links := links.push c.uses
  for uses in links do
    let ks := uses.filterMap fun i => (at_[i]?).join
    if let some k := ks[0]? then
      let old := ks.map (label[·]!)
      let new := label[k]!
      label := label.map fun l => if old.contains l then new else l
  let mut groups : Array (Array Nat) := #[]
  for l in [0:p.order.size] do
    let ks := (Array.range p.order.size).filter (label[·]! == l)
    unless ks.isEmpty do groups := groups.push ks
  return {p with groups := groups.qsort fun a b => a.size > b.size || a.size = b.size && a[0]! < b[0]!}

/-- The groups after a new condition on these unknowns, which can only join some of them. -/
def Problem.joined (p : Problem) (uses : Array Nat) : Problem := Id.run do
  let (old,rest) := p.groups.partition fun g => g.any fun k => uses.contains p.order[k]!
  if old.size ≤ 1 then return p
  let new := old.flatten.qsort (· < ·)
  return {p with groups := (rest.push new).qsort fun a b => a.size > b.size || a.size = b.size && a[0]! < b[0]!}

private def next (g : Nat) : Nat := (g*6364136223846793005+1442695040888963407) % 2^64

private def choose (pool : Array Nat) (g : Nat) (attempt : Nat) : Nat :=
  let r := g >>> 20
  match r % 8 with
  | 0 | 1 | 2 => (r/8) % 12
  | 3 | 4 | 5 => pool.getD ((r/8) % pool.size) attempt
  | 6 => let p := pool.getD ((r/8) % pool.size) 7; (r*r*r*r*r) % (p+1)
  | _ => let k := (r/8) % 257; (r*r*r*r*r*r*r) % 2^k   -- every length of a word is as likely

/-- Values of the defined unknowns at the given places, or the number of places that were computed before
a condition failed, with that condition. -/
def follow (p : Problem) (places : Array Nat) (start : Env) : Except (Nat × Option (Code Bool)) Env := Id.run do
  let mut ρ := start
  for n in [0:places.size] do
    let k := places[n]!
    let some v := p.sources[p.order[k]!]!.pick ρ | return .error (n,none)
    ρ := ρ.set! p.order[k]! v
    if let some c := p.tests[k]!.find? (!·.run ρ) then return .error (n+1,some c)
  return .ok ρ

/-- Defined unknowns at the given places, without any test. -/
def compute (p : Problem) (places : Array Nat) (start : Env) : Env :=
  places.foldl (fun ρ k => ρ.set! p.order[k]! ((p.sources[p.order[k]!]!.pick ρ).getD 0)) start

/-- Values for the unknowns at the given places: every unknown is retried a few times against the
facts it completes, and against those about the unknowns that are computed right after it. Otherwise a run
would end at the first condition on a computed word, such as a balance read from the storage that is not
zero. A `quick` run looks for fewer places where a condition changes. -/
def attemptUntil (p : Problem) (order : Array Nat) (start : Env) (seed : Nat) (quick : Bool) : Except (Nat × Env) Env := Id.run do
  let mut ρ := start
  let mut g := next (seed*7919+13)
  let mut first := true
  let defined (k : Nat) := match p.sources[p.order[k]!]! with | .free => false | _ => true
  let mut done := 0
  for n in [0:order.size] do
    -- These were computed together with the unknown before them.
    if n < done then continue
    let k := order[n]!
    let i := p.order[k]!
    let mut ok := false
    let fixed := defined k
    let behind := if fixed then #[] else (order.extract (n+1) order.size).takeWhile defined
    -- Values where a condition on a computed unknown changes.
    let mut wanted : Array Nat := #[]
    let mut asked := 0
    -- The places where a condition changes are often the only values that satisfy all of them.
    g := next g
    -- One run in three takes the greatest values that fit, one the least, one mixes. One in nine
    -- ignores the places, which gives small values to several unknowns at once.
    -- Two runs in nine give the first unknown a share of the greatest value that its conditions allow,
    -- and the others the same share, or all that is left.
    let shared := seed % 9 = 4 || seed % 9 = 8
    let places := p.tests[k]! ++ (if quick then #[] else p.slopes[k]!) ++ (if shared then p.limits[k]! else #[])
    let lead := if fixed || seed % 5 = 4 then none else
      (p.leads.find? (·.1 == i)).bind fun (_,c) => boundary c.run ρ i
    let edges := if fixed || lead.isSome || places.isEmpty || seed % 9 = 2 || seed % 3 = 2 && g % 3 = 0 && !shared then #[]
      else places.flatMap fun c =>
        let q := fun z => c.run (ρ.set! i z)
        -- An equation may ask for a value next to that of another unknown.
        let near := if quick || c.uses.size > 4 then #[] else c.uses.flatMap fun j =>
          if j = i then #[] else #[ρ[j]!+1,ρ[j]!,ρ[j]!-1].filter q
        match (boundary c.run ρ i).orElse fun _ => if quick then none else boundary c.run ρ i 256 with
        | some z => #[z+1,z] ++ near
        | none => near
    let edges := if seed % 3 = 0 then edges.qsort (· > ·) else if seed % 3 = 1 then edges.qsort (· < ·) else edges
    let turn := if seed % 3 = 2 then (g >>> 9) % 64 else 0
    let (edges,turn) := if shared && !edges.isEmpty then
        let part := #[0,1,4,16,2,40,8,64,30,100][(seed/9) % 10]!
        let edges := edges.qsort (· > ·)
        if seed % 9 = 8 && !first then (edges,0) else (#[max 1 (edges[0]! >>> part)] ++ edges,0)
      else (edges,turn)
    -- What a solver has found is the solution or the number after it, more often than anything else.
    let edges := match lead with
      | some z =>
        -- In the middle of its rounds a solver is anywhere above.
        let above := if p.bounded.contains i then #[z+z/2^16+1,z+z/16+1,2*z+1,z*2^16+1,z*2^64+1] else #[]
        (if (seed/3) % 2 = 0 then #[z,z+1] else #[z+1,z]) ++ above
      | none => edges
    let turn := if lead.isSome then 0 else turn
    if !fixed then first := false
    for attempt in [0:if fixed then 1 else 24] do
      g := next g
      let v := if fixed then p.sources[i]!.pick ρ else if !wanted.isEmpty then wanted.back? else
        (if attempt < edges.size then edges[(attempt+turn) % edges.size]? else none).orElse fun _ => some (choose p.pools[i]! g attempt)
      wanted := wanted.pop
      let some v := v | break
      ρ := ρ.set! i v
      unless p.tests[k]!.all (·.run ρ) do continue
      match follow p behind ρ with
      | .ok ρ' => ρ := ρ'; ok := true; done := n+1+behind.size; break
      | .error (m,some c) =>
        if quick || asked ≥ 3 then continue
        asked := asked+1
        let part := behind.extract 0 m
        let q := fun (ρ : Env) z => let ρ := compute p part (ρ.set! i z); (c.run ρ,ρ)
        if let some z := boundaryIn q ρ then wanted := wanted.push (if (q ρ z).1 then z else z+1)
      | .error (_,none) => continue
    unless ok do return .error (k,ρ)
  return .ok ρ

/-- The same without the place where the run ended. -/
def attemptGroup (p : Problem) (order : Array Nat) (start : Env) (seed : Nat) (quick : Bool) : Option Env :=
  (attemptUntil p order start seed quick).toOption

/-- One run. The first group is tried once, since it is the hardest to find, and the others until they
fit. Otherwise a run would need luck in all of them at the same time. -/
def attempt (p : Problem) (seed : Nat) (quick := false) : Option Env := Id.run do
  let mut ρ : Env := Array.replicate (frame+4) 0
  for n in [0:p.groups.size] do
    let mut found := none
    for again in [0:if n = 0 then 1 else 60] do
      found := attemptGroup p p.groups[n]! ρ (seed+again*1009) quick
      if found.isSome then break
    let some ρ' := found | return none
    ρ := ρ'
  return some ρ

/-- The same run, given up before a new try if the thread has used `stop` heartbeats. In a long loop one try can take
thousands of times longer than a usual run, and a run may have sixty of them for a group. -/
def attemptWithin (p : Problem) (stop seed : Nat) : BaseIO (Option Env) := do
  let mut ρ : Env := Array.replicate (frame+4) 0
  for n in [0:p.groups.size] do
    let mut found := none
    for again in [0:if n = 0 then 1 else 60] do
      if (← IO.getNumHeartbeats) > stop then return none
      found := attemptGroup p p.groups[n]! ρ (seed+again*1009) false
      if found.isSome then break
    let some ρ' := found | return none
    ρ := ρ'
  return some ρ

/-- A run whose values satisfy the facts and not the goal. -/
def sample (p : Problem) (seed : Nat) (quick := false) : Option Env := (attempt p seed quick).filter fun ρ => !p.goal.run ρ

/-- Recomputes defined unknowns and tests everything, each fact as soon as its unknowns have values. -/
def valid (p : Problem) (ρ : Env) : Option Env := Id.run do
  let mut ρ := ρ
  for k in [0:p.order.size] do
    let i := p.order[k]!
    match p.sources[i]! with
    | .free => pure ()
    | s => let some v := s.pick ρ | return none
           ρ := ρ.set! i v
    unless p.tests[k]!.all (·.run ρ) do return none
  if p.goal.run ρ then return none else return some ρ

/-- The same after one unknown of a valid choice got another value. Only what depends on it is computed and
tested again: a problem has dozens of definitions, and a search for the greatest value asks many times. -/
def renewed (p : Problem) (ρ : Env) (i v : Nat) : Option Env := Id.run do
  let mut ρ := ρ.set! i v
  let mut changed := (Array.replicate (frame+4) false).set! i true
  let mut found := false
  for k in [0:p.order.size] do
    let j := p.order[k]!
    if j = i then found := true
    unless found do continue
    if j ≠ i then
      match p.sources[j]! with
      | .free => pure ()
      | s => if s.uses.any (changed[·]!) then
          let some w := s.pick ρ | return none
          if w ≠ ρ[j]! then
            ρ := ρ.set! j w
            changed := changed.set! j true
    unless p.tests[k]!.all fun c => !c.uses.any (changed[·]!) || c.run ρ do return none
  if p.goal.uses.any (changed[·]!) && p.goal.run ρ then return none
  return some ρ

/-- Lowers the values one at a time while the example stays valid. -/
def shrink (p : Problem) (ρ : Env) : Env := Id.run do
  let mut ρ := ρ
  for _ in [0:40] do
    let mut changed := false
    for i in p.order do
      if let .free := p.sources[i]! then
        let v := ρ[i]!
        for w in [0,1,2,3,v/2^64,v/2^16,v/16,v/2] ++ (List.range (v.log2+1)).reverse.map (v-2^·) do
          if w < ρ[i]! then
            if let some ρ' := valid p (ρ.set! i w) then
              ρ := ρ'; changed := true
              break
    unless changed do break
  return ρ

/-- What has to be equal for two entries of a table to be the same one, or `none` for other terms. -/
partial def sameEntry (a b : Expr) : Option (Array (Expr × Expr)) := do
  guard (a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs = b.getAppNumArgs && a.getAppFn.isFVar)
  let mut out := #[]
  for (x,y) in a.getAppArgs.zip b.getAppArgs do out := out ++ (← parts x y)
  return out
where
  parts (x y : Expr) : Option (Array (Expr × Expr)) := do
    if x == y then return #[]
    if x.isAppOfArity ``List.cons 3 && y.isAppOfArity ``List.cons 3 then
      return (← parts (x.getArg! 1) (y.getArg! 1)) ++ (← parts (x.getArg! 2) (y.getArg! 2))
    if x.isAppOf ``List.cons || y.isAppOf ``List.cons || x.isAppOf ``List.nil || y.isAppOf ``List.nil then none
    if let (some n,some m) := (lit? x,lit? y) then if n ≠ m then none
    if x.isStringLit || y.isStringLit then none
    return #[(x,y)]

/-- Value of a term without unknowns. -/
partial def value? (e : Expr) : Option Nat :=
  if let some n := lit? e then some n
  else if e.isConstOf ``EVM.modulus then some EVM.modulus
  else Id.run do
    for (n,f) in ([(``HAdd.hAdd,(·+·)),(``HSub.hSub,(·-·)),(``HMul.hMul,(·*·)),(``HDiv.hDiv,(·/·)),
        (``HPow.hPow,pow)] : List (Name × (Nat → Nat → Nat))) do
      if let some (a,b) := bin? e n then
        let some a := value? a | return none
        let some b := value? b | return none
        return some (f a b)
    return none

def literals (e : Expr) : Array Nat :=
  (heads (fun e => (value? e).isSome) e).toArray.filterMap value?

/-- Whether a number occurs in a fact. One such as `frame.readOnly = false` leaves all values as they are. -/
def speaksOfNumbers (e : Expr) : MetaM Bool := do
  if (e.find? fun e => e.isLambda || e.isForall || e.isLet).isSome then return true
  let seen ← IO.mkRef ({} : ExprSet)
  let found ← IO.mkRef false
  e.forEach' fun t => do
    if (← found.get) || (← seen.get).contains t then return false
    seen.modify (·.insert t)
    if (← inferType t).isConstOf ``Nat then found.set true
    return true
  found.get

/-- The unknowns in a number that is written in words, each with what it takes from the value of the number: the words of
`low + high*2^256`, also if there are more of them, or `x` itself in `x % 2^256 + x/2^256*2^256`. -/
def words? (e : Expr) : Option (Array (Expr × (Nat → Nat))) := do
  let rec parts (e : Expr) (fuel : Nat) : List (Expr × Nat) := match fuel, bin? e ``HAdd.hAdd with
    | fuel+1, some (a,b) => parts a fuel ++ parts b fuel
    | _, _ => match bin? e ``HMul.hMul with
      | some (a,b) => match lit? b, lit? a with
        | some k, _ => [(a,k)]
        | _, some k => [(b,k)]
        | _, _ => [(e,1)]
      | none => [(e,1)]
  let all := parts e 8
  guard (1 < all.length)
  if let [(low,1),(high,k)] := all then
    if let (some (x,m),some (y,n)) := (bin? low ``HMod.hMod,bin? high ``HDiv.hDiv) then
      guard (x.isFVar && x == y && k == EVM.modulus && lit? m == some k && lit? n == some k)
      return #[(x,id)]
  let mut out := #[]
  for i in [0:all.length] do
    let (x,_) ← all.find? (·.2 == EVM.modulus^i)
    guard (x.isFVar && !out.any (·.1 == x))
    out := out.push (x,fun n => if i+1 = all.length then n / EVM.modulus^i else n / EVM.modulus^i % EVM.modulus)
  return out

/-- The least or the greatest number with a property, if `h` denies the property for the number before or
after `x` and another fact states it for `x`. -/
def extreme? (hyps : Array Expr) (h : Expr) : Option Expr := do
  let mut e := h.consumeMData
  while e.isArrow do e := e.bindingBody!
  let next := e.find? fun t => match t.getAppFnArgs with
    | (``HSub.hSub,#[_,_,_,_,x,k]) | (``HAdd.hAdd,#[_,_,_,_,x,k]) => lit? k == some 1 && (lit? x).isNone
    | _ => false
  let t ← next
  let x := t.getArg! 4
  let fact := fun (r : Name) (a b : Expr) => hyps.any fun h' => match h'.consumeMData.getAppFnArgs with
    | (r',#[_,_,c,d]) => r' == r && c == a && d == b
    | _ => false
  let there := match (e.replace fun u => if u == t then some x else none).getAppFnArgs with
    | (``LT.lt,#[_,_,a,b]) => fact ``LE.le b a
    | (``LE.le,#[_,_,a,b]) => fact ``LT.lt b a
    | (``Not,#[c]) => hyps.contains c
    | _ => false
  if there then some x else none

def setup (hyps : Array Expr) (goal : Expr) : MetaM Problem := do
  let run : B Problem := do
    let goal' ← prop goal [] 60
    let mut codes := #[]
    for (h,n) in (← hyps.toList.zipIdx.mapM fun (h,n) => return (← (conjuncts h : MetaM _)).map ((·,n))).flatten do
      -- A fact that cannot be evaluated is dropped, which the report mentions.
      try codes := codes.push (h,← prop h [] 60,n) catch _ =>
        let numeric ← speaksOfNumbers h
        modify fun s => {s with sampled := true, loose := s.loose || numeric, dropped := if numeric then s.dropped.push h else s.dropped}
    -- Entries of a table at the same place have the same value.
    let entries := (← get).atoms.filter (·.isApp)
    let mut shared := #[]
    for k in [0:entries.size] do
      for l in [0:k] do
        if let some ps := sameEntry entries[k]! entries[l]! then
          if ps.isEmpty then continue
          let both ← try
              let mut same : Code Bool := ⟨#[],fun _ => true⟩
              for (x,y) in ps do
                same := map₂ (· && ·) same (map₂ (· == ·) (← term x [] 60) (← term y [] 60))
              let (a,b) := (← term entries[k]! [] 60,← term entries[l]! [] 60)
              let to (r : Nat → Nat → Bool) := map₂ (fun s t => !s || t) same (map₂ r a b)
              pure (some (to (· == ·),to (decide <| · ≤ ·)))
            catch _ => pure none
          if let some r := both then shared := shared.push r
    let mut sources : Array Source := Array.replicate (← get).atoms.size .free
    let index (e : Expr) : B (Option Nat) := return (← get).atoms.findIdx? (· == e)
    let free (sources : Array Source) (i : Nat) : Bool := match sources[i]? with | some .free => true | _ => false
    let reaches (sources : Array Source) (start : Array Nat) (i : Nat) : Bool := Id.run do
      let mut todo := start.toList; let mut seen : List Nat := []
      for _ in [0:2000] do
        match todo with
        | [] => return false
        | j :: r =>
          if j == i then return true
          todo := r
          unless seen.contains j do
            seen := j :: seen
            todo := (sources[j]?.map (·.uses.toList)).getD [] ++ todo
      return true
    for h in hyps do
      -- What a long division has left follows from the part of the quotient that it has found.
      let equation := match h.consumeMData.getAppFnArgs with
        | (``Math.Division.Inv,#[a,b,q,r]) => some (r,mkNatSub a (mkNatMul q b))
        | _ => eq? h
      if let some (a,b) := equation then
        for (x,y) in [(a,b),(b,a)] do
          -- a number in several words gives a value to each of them
          if let some words := words? x then
            let c ← term y [] 60
            -- one of them may have a value already, such as an upper word that is zero
            for (w,part) in words do
              if let some i ← index w then
                unless !free sources i || reaches sources c.uses i do
                  sources := sources.set! i (.value ⟨c.uses,fun ρ => part (c.run ρ)⟩)
          if let some i ← index x then
            if free sources i then
              let c ← term y [] 60
              unless reaches sources c.uses i do sources := sources.set! i (.value c)
      let optimum? := match h with
        | .app (.app (.const ``Math.IsMax _) P) x => some (true,P,x)
        | .app (.app (.const ``Math.IsMin _) P) x => some (false,P,x)
        | _ => none
      if let some (max,P,x) := optimum? then
        if let some i ← index x then
          if free sources i then
            let c ← try
                let c ← withLocalDeclD `z (mkConst ``Nat) fun z => prop (P.beta #[z]) [(z.fvarId!,frame)] 60
                pure (some c)
              catch _ => pure none
            if let some c := c then
              unless reaches sources c.uses i do sources := sources.set! i (.best max frame c)
    -- What a solver has found is the last number of its condition, unless another fact says more. As a
    -- free unknown it would hardly ever fit large values of the others.
    let mut bounded := #[]
    for h in hyps do
      let .app (.app (.const ``Math.Top _) P) x := h | continue
      let some i ← index x | continue
      unless free sources i do continue
      let c ← try
          let c ← withLocalDeclD `z (mkConst ``Nat) fun z => prop (P.beta #[z]) [(z.fvarId!,frame)] 60
          pure (some c)
        catch _ => pure none
      if let some c := c then
        unless reaches sources c.uses i do
          sources := sources.set! i (.best true frame c)
          bounded := bounded.push i
    let atoms := (← get).atoms
    -- Definitions get values as soon as they can, and first come the unknowns that most of them
    -- depend on. The others then meet conditions about known numbers.
    let mut weight := Array.replicate atoms.size 0
    for src in sources do
      let mut seen : Array Nat := #[]
      let mut todo := src.uses.toList
      while !todo.isEmpty do
        let j := todo.head!
        todo := todo.tail!
        unless seen.contains j do
          seen := seen.push j
          todo := (sources[j]?.map (·.uses.toList)).getD [] ++ todo
      for j in seen do weight := weight.modify j (·+1)
    let ranked := (Array.range atoms.size).qsort fun i j => weight[i]! > weight[j]! || weight[i]! = weight[j]! && i < j
    -- What a solver has found so far comes after the numbers of its constraint: they leave few values.
    let mut after : Array (Array Nat) := Array.replicate atoms.size #[]
    let mut leads : Array (Nat × Code Bool) := #[]
    for h in hyps do
      let found := match h.getAppFnArgs with
        | (``Math.Top,#[P,x]) => some (P,#[x])
        | (``Math.Octave.Inv,#[P,_,x,y]) | (``Math.Halving.Inv,#[P,_,x,y]) => some (P,#[x,y])
        | _ => none
      if let some (P,xs) := found then
        let c ← try
            let c ← withLocalDeclD `z (mkConst ``Nat) fun z => prop (P.beta #[z]).headBeta [(z.fvarId!,frame)] 60
            pure (some c)
          catch _ => pure none
        if let some c := c then
          for x in xs do
            if let some i ← index x then
              let us := c.uses.filter (· < atoms.size)
              if free sources i && !reaches sources us i then
                after := after.set! i us
                -- A search over exponents compares powers of 2.
                let power := h.isAppOf ``Math.Octave.Inv
                leads := leads.push (i,⟨c.uses.push i,fun ρ =>
                  c.run (put ρ frame (if power then 2^(min ρ[i]! 300)/2 else ρ[i]!))⟩)
    -- The same holds for a least or a greatest number. The fact about the number beside it changes there.
    for (h,c,_) in codes do
      let some i ← (extreme? hyps h).bindM index | continue
      let us := c.uses.filter (· != i)
      if free sources i && after[i]!.isEmpty && !reaches sources us i then
        after := after.set! i us
        leads := leads.push (i,c)
    let mut order := #[]
    for _ in [0:atoms.size] do
      let ready := ranked.filter fun i => !order.contains i && sources[i]!.uses.all order.contains
      let defined := ready.find? fun i => match sources[i]! with | .free => false | _ => true
      let some i := defined <|> ready.find? (fun i => after[i]!.all order.contains) <|> ready[0]? | break
      order := order.push i
    let placeOf := fun (c : Code Bool) => Id.run do
      let mut last := 0
      for k in [0:order.size] do if c.uses.contains order[k]! then last := k
      return last
    let place := fun (all : Array (Array (Code Bool))) (c : Code Bool) =>
      if order.size > 0 then all.modify (placeOf c) (·.push c) else all
    let mut tests := Array.replicate order.size #[]
    let mut slopes := tests
    let mut limits := tests
    let mut placed := #[]
    for (h,c,n) in codes do
      tests := place tests c
      placed := placed.push (n,placeOf c,c)
      let places := (Array.range order.size).filter fun k => c.uses.contains order[k]!
      if places.size ≤ 4 then
        for k in places.pop do
          if let .free := sources[order[k]!]! then limits := limits.modify k (·.push c)
      if let some (a,b) := eq? h then
        slopes := place slopes (map₂ (fun a b => decide (a ≤ b)) (← term a [] 60) (← term b [] 60))
    for (c,slope) in shared do
      tests := place tests c
      placed := placed.push (hyps.size,placeOf c,c)
      slopes := place slopes slope
    let mut pool := #[0,1,2,3,2^256-1]
    for e in hyps.push goal do
      for n in literals e do pool := pool ++ #[n-1,n,n+1,n/2]
    let mut pools := #[]
    for a in atoms do
      let mut own := #[]
      for h in hyps do
        if h.containsFVar (if let .fvar x := a then x else ⟨`none⟩) then
          for n in literals h do own := own ++ #[n-1,n,n+1,n/2,n.log2]
      pools := pools.push (own ++ pool)
    return ({atoms, sources, order, tests, slopes, limits, derived := (Array.range atoms.size).filter (!after[·]!.isEmpty), leads, bounded, placed, goal := guarded goal' (← get).needs, pools, sampled := (← get).sampled, guessed := (← get).guessed, loose := (← get).loose, dropped := (← get).dropped, facts := codes.map fun (e,c,_) => (e,c)} : Problem).regroup
  (run.run' {} : MetaM Problem)

/-- The problem without the tests of some facts, by their numbers. What they define stays. -/
def Problem.without (p : Problem) (left : Nat → Bool) : Problem := Id.run do
  let mut tests : Array (Array (Code Bool)) := Array.replicate p.order.size #[]
  for (n,k,c) in p.placed do unless left n do tests := tests.modify k (·.push c)
  return ({p with tests, peaks := {}} : Problem).regroup

/-- The problem for a solver that has not finished. Its last result is at least the solution, not the solution
itself: with that value no further round would follow. The unknowns keep their order. -/
def Problem.released (p : Problem) : Problem := Id.run do
  let mut p := {p with peaks := {}}
  for i in p.bounded do
    if let .best _ slot c := p.sources[i]! then
      p := {p with
        sources := p.sources.set! i .free
        derived := p.derived.push i
        leads := p.leads.push (i,⟨c.uses.push i,fun ρ => c.run (put ρ slot ρ[i]!)⟩)}
  return p

/-- Up to `count` choices of values that satisfy all facts. -/
def Problem.models (p : Problem) (count runs : Nat) (start : Nat := 0) (quick := false) : Array Env := Id.run do
  if p.loose || p.atoms.size ≥ frame || p.order.size < p.atoms.size then return #[]
  let mut out := #[]
  for seed in [start:start+runs] do
    if let some ρ := (sample p seed quick).bind (valid p) then
      unless out.contains ρ do out := out.push ρ
      if out.size ≥ count then break
  return out

/-- The same choices, with an end to the search when the thread has used `stop` heartbeats. -/
def Problem.modelsWithin (p : Problem) (stop count runs start : Nat) : BaseIO (Array Env) := do
  if p.loose || p.atoms.size ≥ frame || p.order.size < p.atoms.size then return #[]
  let mut out := #[]
  for seed in [start:start+runs] do
    if (← IO.getNumHeartbeats) > stop then break
    if let some ρ := ((← attemptWithin p stop seed).filter fun ρ => !p.goal.run ρ).bind (valid p) then
      unless out.contains ρ do out := out.push ρ
      if out.size ≥ count then break
  return out

/-- The choice with the unknown at one place replaced. What a definition or a solver derives from it is
found again, and everything else stays. -/
def Problem.change (p : Problem) (ρ : Env) (place v : Nat) : Option Env := Id.run do
  let mut ρ := ρ.set! p.order[place]! v
  unless p.tests[place]!.all (·.run ρ) do return none
  for k in [place+1:p.order.size] do
    if let .free := p.sources[p.order[k]!]! then pure ()
    else
      let some v := p.sources[p.order[k]!]!.pick ρ | return none
      ρ := ρ.set! p.order[k]! v
    unless p.tests[k]!.all (·.run ρ) do
      let again := (Array.range p.order.size).filter fun l => place < l && l ≤ k && (l = k || p.derived.contains p.order[l]!)
      let some first := again[0]? | return none
      let again := (Array.range p.order.size).filter fun l => first ≤ l && l ≤ k && (again.contains l ||
        match p.sources[p.order[l]!]! with | .free => false | _ => true)
      let some ρ' := [0,3].findSome? fun seed => attemptGroup p again ρ seed false | return none
      ρ := ρ'
  return if p.goal.run ρ then none else some ρ

private def isFree (p : Problem) (i : Nat) : Bool := match p.sources[i]? with | some .free => true | _ => false

/-- A valid choice with one unknown as large as the facts allow. -/
private def raise (p : Problem) (ρ : Env) (i : Nat) : Option Env := Id.run do
  -- The conditions between free unknowns are cheap. The others need the consequences of the value.
  let own := p.tests.flatten.filter fun c => c.uses.contains i && c.uses.all (isFree p)
  let fits := fun v => let new := ρ.set! i v; if own.all (·.run new) then renewed p ρ i v else none
  let mut best := none
  -- the greatest length that fits, by halving
  let mut lo := ρ[i]!.log2
  let mut hi := 257
  while hi-lo > 1 do
    let k := (lo+hi)/2
    match (fits (2^k)).orElse fun _ => fits (2^k-1) with
    | some ρ' => best := some ρ'; lo := k
    | none => hi := k
  return best

/-- The same, asked only once for each choice and unknown. -/
private def raiseOnce (i : Nat) (ρ : Env) : StateM Problem (Option Env) := do
  -- a plain hash of numbers sees only their last 64 bits, and many of these are powers of 2
  let key := (ρ.foldl (fun h n => mixHash h (hash (n % (2^61-1)))) 7,i)
  if let some (ρ',r) := (← get).peaks[key]? then if ρ' == ρ then return r
  let r := raise (← get) ρ i
  modify fun p => {p with peaks := p.peaks.insert key (ρ,r)}
  return r

/-- A choice that satisfies the facts and not `c`, from the given valid ones, by raising the unknowns of `c`.
A bound may hold for one of them only until another is raised, such as the factors of a product and the
number that divides it, so every unknown has a second turn. -/
def Problem.escape (p : Problem) (c : Code Bool) (ρs : Array Env) : Option Env × Problem := Id.run <| StateT.run (s := p) do
  let free := p.order.filter fun i => isFree p i && c.uses.contains i
  for ρ in ρs do
    let mut ρ := ρ
    for i in free ++ free do
      if let some ρ' ← raiseOnce i ρ then
        if !c.run ρ' then return some ρ'
        ρ := ρ'
  return none

/-- Variants of the given choices with one unknown as large as the facts allow, and variants with all
of them raised in turn. They show which values can leave a word. -/
def Problem.raised (p : Problem) (ρs : Array Env) (count : Nat := 12) : Array Env := Id.run do
  let free := p.order.filter (isFree p)
  let raise := raise p
  let mut out := ρs
  for ρ in ρs do
    let ρ' := free.foldl (fun ρ i => (raise ρ i).getD ρ) ρ
    unless out.contains ρ' do out := out.push ρ'
  let full := out.size+count
  for i in free do
    if out.size ≥ full then break
    if let some ρ' := ρs.findSome? (raise · i) then
      unless out.contains ρ' do out := out.push ρ'
  return out

/-- A condition over the unknowns of the problem, if it can be evaluated exactly. -/
def Problem.compile (p : Problem) (e : Expr) : MetaM (Option (Code Bool)) := do
  try
    let (c,s) ← (prop e [] 60).run {atoms := p.atoms}
    return if s.atoms.size > p.atoms.size || s.loose then none else some (guarded c s.needs)
  catch _ => return none

/-- One more unknown. -/
def Problem.extend (p : Problem) (x : Expr) : Problem :=
  {p with
    atoms := p.atoms.push x
    sources := p.sources.push .free
    order := p.order.push p.atoms.size
    tests := p.tests.push #[]
    slopes := p.slopes.push #[]
    limits := p.limits.push #[]
    groups := p.groups.push #[p.order.size]
    pools := p.pools.push (p.pools[0]?.getD #[0,1,2,3,2^256-1])}

/-- One more condition for the values. It is tested first: the others hold for most values already. -/
def Problem.add (p : Problem) (c : Code Bool) : Problem := Id.run do
  if p.order.isEmpty then return p
  let mut last := 0
  for k in [0:p.order.size] do if c.uses.contains p.order[k]! then last := k
  return ({p with tests := p.tests.modify last (#[c] ++ ·), peaks := {}} : Problem).joined c.uses

/-- Other values for the last unknown of the condition, if a choice does not satisfy it. -/
def Problem.repair (p : Problem) (c : Code Bool) (ρ : Env) (tries : Nat := 9) : Option Env := Id.run do
  if c.run ρ then return some ρ
  let mut last := none
  for k in [0:p.order.size] do if c.uses.contains p.order[k]! then last := some k
  let some k := last | return none
  if let .free := p.sources[p.order[k]!]! then
    for seed in [0:tries] do
      if let some ρ' := (attemptGroup p #[k] ρ seed false).bind (valid p) then return some ρ'
  return none

/-- The choices that satisfy one more condition, some with another value for an unknown. After three
that cannot be changed the others are only tested. -/
def Problem.keep (p : Problem) (c : Code Bool) (ρs : Array Env) : Array Env := Id.run do
  let mut out := #[]
  let mut missed := 0
  for ρ in ρs do
    let new := if c.run ρ then some ρ else if missed < 3 then p.repair c ρ (if missed = 0 then 9 else 3) else none
    match new with
    | some ρ' => unless out.contains ρ' do out := out.push ρ'
    | none => missed := missed+1
  return out

end Refute
end Hence.Core.Tactic
