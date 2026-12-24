import Hence.Core.Tactic.Model

/-!
Sample values by repair.

A run chooses the unknowns one after the other and never takes a value back. On a long path that fails: a fact
about a late word, such as the answer of a call that must be 1, is often decided by a value chosen long before.
Here every unknown has a value from the beginning, and as long as a fact fails, one of the unknowns behind it
gets a value that makes it true and breaks as little else as possible. Facts that go on failing count more and
more, so the search leaves a place where every single change makes things worse.
-/
namespace Hence.Core.Tactic.Refute

/-- What depends on what among the unknowns of a group. All numbers are places in the order of the problem. -/
structure Net where
  group : Array Nat
  /-- The unknowns that may be chosen, for each place. -/
  roots : Array (Array Nat)
  /-- What is computed again after a new value for the unknown at a place. -/
  after : Array (Array Nat)
  tests : Array (Nat × Code Bool)
  /-- The tests that such a new value can change. -/
  touched : Array (Array Nat)
  /-- The constraint of a solver whose result is free, for each place. -/
  leads : Array (Option (Code Bool))

private def merge (a b : Array Nat) : Array Nat := b.foldl (fun a i => if a.contains i then a else a.push i) a

def Problem.net (p : Problem) (group : Array Nat) : Net := Id.run do
  let size := p.order.size
  let mut place : Array Nat := Array.replicate p.atoms.size size
  for k in [0:size] do place := place.set! p.order[k]! k
  let mut roots : Array (Array Nat) := Array.replicate size #[]
  let mut after := roots
  let mut touched := roots
  let mut leads : Array (Option (Code Bool)) := Array.replicate size none
  let from_ (roots : Array (Array Nat)) (uses : Array Nat) : Array Nat :=
    uses.foldl (fun out i => merge out (roots.getD (place.getD i size) #[])) #[]
  for k in group do
    let i := p.order[k]!
    match p.sources[i]! with
    | .free =>
      let lead := (p.leads.find? (·.1 == i)).map (·.2)
      leads := leads.set! k lead
      let behind := match lead with | some c => from_ roots (c.uses.filter (· != i)) | none => #[]
      for r in behind do after := after.modify r (·.push k)
      roots := roots.set! k (behind.push k)
    | s =>
      let behind := from_ roots s.uses
      for r in behind do after := after.modify r (·.push k)
      roots := roots.set! k behind
  let mut tests := #[]
  for k in group do
    for c in p.tests[k]! do
      for r in from_ roots c.uses do touched := touched.modify r (·.push tests.size)
      tests := tests.push (k,c)
  return {group,roots,after,tests,touched,leads}

/-- The values at the given places, computed again. The free result of a solver stays as long as it fits. -/
private def renew (p : Problem) (net : Net) (places : Array Nat) (start : Env) : Env := Id.run do
  let mut ρ := start
  for k in places do
    let i := p.order[k]!
    match p.sources[i]! with
    | .free =>
      let some c := net.leads[k]! | continue
      if p.tests[k]!.all (·.run ρ) then continue
      let here := ρ
      let some z := boundary fun z => c.run (here.set! i z) | continue
      ρ := ρ.set! i z
      unless p.tests[k]!.all (·.run ρ) do
        ρ := ρ.set! i (z+1)
        unless p.tests[k]!.all (·.run ρ) do ρ := ρ.set! i z
    | s => ρ := ρ.set! i ((s.pick ρ).getD 0)
  return ρ

/-- Repairs the values of a group, with at most so many thousands of heartbeats. They count the work the same way
on every machine, and the conditions differ too much to count how many were tested. -/
def mend (p : Problem) (net : Net) (start : Env) (seed most : Nat) : BaseIO (Option Env) := do
  let first ← IO.getNumHeartbeats
  let spent : BaseIO Bool := return (← IO.getNumHeartbeats) - first > 1000*most
  let mut ρ := renew p net net.group start
  let mut g := next (seed*104729+7)
  let mut weight : Array Nat := Array.replicate net.tests.size 1
  let slow (k : Nat) := net.leads[k]!.isSome || match p.sources[p.order[k]!]! with | .best .. => true | _ => false
  let cost (places : Array Nat) := places.foldl (fun n k => n + if slow k then 300 else 1) 1
  while !(← spent) do
    let here := ρ
    let bad := (Array.range net.tests.size).filter fun t => !(net.tests[t]!.2.run here)
    if bad.isEmpty then return some ρ
    g := next g
    let t := bad[(g >>> 20) % bad.size]!
    let (k,c) := net.tests[t]!
    let needed := c.uses
    -- the unknowns behind the fact, the last ones first
    let mut roots : Array Nat := #[]
    for n in net.group do if needed.contains p.order[n]! then roots := merge roots net.roots[n]!
    let loss (ρ : Env) (r : Nat) := net.touched[r]!.foldl (fun n t => if net.tests[t]!.2.run ρ then n else n+weight[t]!) 0
    let mut best : Option (Int × Env) := none
    g := next g
    let turn := (g >>> 20) % (max 1 roots.size)
    for n in [0:min roots.size 8] do
      if ← spent then return none
      let r := roots[(n+turn) % roots.size]!
      let i := p.order[r]!
      -- what lies between the unknown and the fact
      let between := net.after[r]!.filter fun k => net.group.any fun n => needed.contains p.order[n]! && (n = k || net.after[r]!.contains k && k < n)
      let price := cost between
      let to (c : Code Bool) (z : Nat) := c.run (renew p net between (here.set! i z))
      let q := to c
      let mut values : Array Nat := #[]
      if let some c := net.leads[r]! then
        if let some z := boundary fun z => c.run (here.set! i z) then
          values := values ++ #[z,z+1]
          if p.bounded.contains i || p.derived.contains i then values := values ++ #[z+z/2^16+1,z+z/16+1,2*z+1]
      if price < 50 then
        for c in #[c] ++ p.slopes[k]!.filter (·.uses == c.uses) do
          for top in [300,256] do
            if let some z := boundary (to c) top then values := values ++ #[z,z+1]
      let pool := p.pools[i]!
      for a in [0:if price < 50 then 40 else 6] do
        g := next g
        values := values.push (if a < 4 then a else choose pool g a)
      values := (values.foldl (fun out z => if out.contains z || z = here[i]! then out else out.push z) #[]).filter q
      let before := loss here r
      for z in values.extract 0 8 do
        let ρ' := renew p net net.after[r]! (here.set! i z)
        let change : Int := (loss ρ' r : Int)-before
        if best.all (change < ·.1) then best := some (change,ρ')
    if let some (change,ρ') := best then
      if change ≤ 0 then ρ := ρ'
      if change < 0 then continue
    for t in bad do weight := weight.modify t (·+1)
  return none

/-- Values that satisfy all conditions, where `c` was added last, from values that satisfy the others. -/
def Problem.mendFrom (p : Problem) (c : Code Bool) (ρs : Array Env) (most : Nat := 120) : BaseIO (Option Env) := do
  if p.atoms.size ≥ frame || p.order.size < p.atoms.size then return none
  let some group := p.groups.find? (·.any fun k => c.uses.contains p.order[k]!) | return none
  let net := p.net group
  for h : n in [0:ρs.size] do
    if let some ρ := (← mend p net ρs[n] n most).bind (valid p) then return some ρ
  return none

/-- One run, with repair of every group that it cannot fill. -/
def Problem.mended (p : Problem) (nets : Array Net) (seed : Nat) (most : Nat := 1000) : BaseIO (Option Env) := do
  let mut ρ : Env := Array.replicate (frame+4) 0
  for net in nets do
    match attemptUntil p net.group ρ seed false with
    | .ok ρ' => ρ := ρ'
    | .error (_,ρ') =>
      let some ρ' ← mend p net ρ' seed most | return none
      ρ := ρ'
  return valid p ρ

end Hence.Core.Tactic.Refute
