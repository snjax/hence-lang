import Hence.Core.Tactic.Loop

/-!
Search for a small counterexample to an open condition. The search only guides the reader:
nothing here takes part in a proof.
-/
namespace Hence.Core.Tactic
open Lean Meta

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

abbrev B := StateT Ctx MetaM

private def union (a b : Array Nat) : Array Nat := b.foldl (fun a i => if a.contains i then a else a.push i) a

private def map₂ {α β γ : Type} (f : α → β → γ) (a : Code α) (b : Code β) : Code γ :=
  ⟨union a.uses b.uses,fun ρ => f (a.run ρ) (b.run ρ)⟩

/-- Slots from `frame` on hold bound variables. -/
def frame : Nat := 64

private def small (w : Nat) : List Nat :=
  [0,1,2,3,4,5,7,8,10,16,17,w-2,w-1,w+1,w+2,2*w,2*w+1,w/2,2^64,2^128,2^256-1]

/-- Growth of numbers is limited: such samples are skipped. -/
private def pow (a b : Nat) : Nat := if a.log2*b > 8192 then 0 else a^b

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
      (``HShiftLeft.hShiftLeft,fun a b => if b > 8192 then 0 else a <<< b)] : List (Name × (Nat → Nat → Nat))) do
    if let some (a,b) := bin? e n then return map₂ f (← term a bound fuel) (← term b bound fuel)
  match e with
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
  | .forallE n t b bi =>
    if ← isProp t then
      let a ← prop t bound fuel; let b ← prop (b.instantiate1 (mkConst ``True.intro)) bound fuel
      return map₂ (fun a b => !a || b) a b
    unless t.isConstOf ``Nat do throwError "not executable: {e}"
    let i := frame + bound.length
    let c ← withLocalDecl n bi t fun x => prop (b.instantiate1 x) ((x.fvarId!,i) :: bound) fuel
    modify ({· with sampled := true})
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
    modify ({· with sampled := true})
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

/-- Boundary of a monotone condition by doubling and halving. -/
def boundary (p : Nat → Bool) : Option Nat := Id.run do
  let first := p 0
  let mut hi := 1
  while p hi == first do
    if hi > 2^300 then return none
    hi := 2*hi
  let mut lo := hi/2
  while hi-lo > 1 do
    let mid := (lo+hi)/2
    if p mid == first then lo := mid else hi := mid
  return some lo

def Source.pick (s : Source) (ρ : Env) : Option Nat :=
  match s with
  | .free => none
  | .value c => some (c.run ρ)
  | .best max slot c =>
    let p := fun z => c.run (put ρ slot z)
    if max then if p 0 then boundary p else none
    else if p 0 then some 0 else (boundary p).map (·+1)

structure Problem where
  atoms : Array Expr
  sources : Array Source
  /-- Unknowns in the order in which they get values. -/
  order : Array Nat
  /-- Conditions to test after each unknown. -/
  tests : Array (Array (Code Bool))
  goal : Code Bool
  pools : Array (Array Nat)
  sampled : Bool

private def next (g : Nat) : Nat := (g*6364136223846793005+1442695040888963407) % 2^64

private def choose (pool : Array Nat) (g : Nat) (attempt : Nat) : Nat :=
  let r := g >>> 20
  match r % 8 with
  | 0 | 1 | 2 => (r/8) % 12
  | 3 | 4 | 5 => pool.getD ((r/8) % pool.size) attempt
  | 6 => let p := pool.getD ((r/8) % pool.size) 7; (r*r*r*r*r) % (p+1)
  | _ => (r/8) % 1000

/-- One run: every unknown is retried a few times against the facts it completes. -/
def sample (p : Problem) (seed : Nat) : Option Env := Id.run do
  let mut ρ : Env := Array.replicate p.atoms.size 0
  let mut g := next (seed*7919+13)
  for k in [0:p.order.size] do
    let i := p.order[k]!
    let mut ok := false
    let fixed := match p.sources[i]! with | .free => false | _ => true
    for attempt in [0:if fixed then 1 else 24] do
      g := next g
      let v := if fixed then p.sources[i]!.pick ρ else some (choose p.pools[i]! g attempt)
      let some v := v | break
      ρ := ρ.set! i v
      if p.tests[k]!.all (·.run ρ) then ok := true; break
    unless ok do return none
  return if p.goal.run ρ then none else some ρ

/-- Recomputes defined unknowns and tests everything. -/
def valid (p : Problem) (ρ : Env) : Option Env := Id.run do
  let mut ρ := ρ
  for i in p.order do
    match p.sources[i]! with
    | .free => pure ()
    | s => let some v := s.pick ρ | return none
           ρ := ρ.set! i v
  if p.tests.all (·.all (·.run ρ)) && !p.goal.run ρ then return some ρ else return none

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

def setup (hyps : Array Expr) (goal : Expr) : MetaM Problem := do
  let run : B Problem := do
    let goal' ← prop goal [] 60
    let mut codes := #[]
    for h in hyps do
      -- A fact that cannot be evaluated is dropped, which the report mentions.
      try codes := codes.push (h,← prop h [] 60) catch _ => modify ({· with sampled := true})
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
      if let some (a,b) := eq? h then
        for (x,y) in [(a,b),(b,a)] do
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
    let atoms := (← get).atoms
    let mut order := #[]
    for _ in [0:atoms.size] do
      for i in [0:atoms.size] do
        unless order.contains i do
          if (sources[i]!.uses.all order.contains) then order := order.push i
    let mut tests := Array.replicate order.size #[]
    for (_,c) in codes do
      let mut last := 0
      for k in [0:order.size] do if c.uses.contains order[k]! then last := k
      if order.size > 0 then tests := tests.modify last (·.push c)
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
    return {atoms, sources, order, tests, goal := goal', pools, sampled := (← get).sampled}
  (run.run' {} : MetaM Problem)

structure Example where
  values : Array (Expr × Nat)
  sampled : Bool

/-- A smallest example found within the given number of runs. -/
def search (hyps : Array Expr) (goal : Expr) (runs : Nat := 3000) : MetaM (Option Example) := do
  let p ← try setup hyps goal catch _ => return none
  if p.atoms.size > frame || p.order.size < p.atoms.size then return none
  let mut best : Option (Nat × Env) := none
  let mut found := 0
  for seed in [0:runs] do
    if seed % 64 == 0 then Core.checkInterrupted
    if let some ρ := sample p seed then
      let some ρ := valid p ρ | continue
      let ρ := shrink p ρ
      let size := ρ.foldl (fun a v => a+v.log2+min v 3) 0
      if best.all (size < ·.1) then best := some (size,ρ)
      found := found+1
      if found ≥ 6 then break
  let some (_,ρ) := best | return none
  return some {values := p.atoms.mapIdx (fun i a => (a,ρ[i]!)), sampled := p.sampled}

/-- A short form for numbers near powers. -/
def show? (n : Nat) : String := Id.run do
  if n < 2^40 then return toString n
  for k in [n.log2,n.log2+1] do
    for (d,s) in [(0,""),(1,"-1"),(2,"-2")] do if n+d = 2^k then return s!"2^{k}{s}"
    if n = 2^k+1 then return s!"2^{k}+1"
  let ten := (toString n).length-1
  if n = 10^ten then return s!"10^{ten}"
  return toString n

end Refute
end Hence.Core.Tactic
