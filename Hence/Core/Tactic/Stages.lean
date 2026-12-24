import Hence.Core.Tactic.Arith
import Hence.Core.Tactic.Report

/-!
Sample values for as many facts as possible.

Without values every comparison costs a proof attempt, also those that are false. A search by chance finds none
if the facts leave few of them, and there are none if the facts contradict each other. So the search goes on
from one choice of values: it takes a fact that does not hold and changes an unknown behind it, as long as fewer
facts are left. What is still false in the end does not count until it is learned. A question that comes up
before that cannot use it, and afterwards the values tell which questions it would have to decide.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Refute

/-- The unknowns that some others depend on, with these. -/
def Problem.behind (p : Problem) (from_ : Array Nat) : Ordered.Set Nat := Id.run do
  let mut seen := {}
  let mut todo := from_
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    todo := todo ++ (p.sources[i]?.map (·.uses)).getD #[]
  return seen

/-- The values with everything found again that is defined, as far as `among` has it. An optimum that does not
exist counts as 0, and the tests show whether that does harm. -/
def Problem.derive (p : Problem) (ρ : Env) (among : Option (Ordered.Set Nat) := none) : Env := Id.run do
  let mut ρ := ρ
  for i in p.order do
    if among.any (!·.contains i) then continue
    match p.sources[i]! with
    | .free => pure ()
    | s => ρ := ρ.set! i ((s.pick ρ).getD 0)
  return ρ

/-- The tests that do not hold, with the numbers of their facts. -/
def Problem.broken (p : Problem) (ρ : Env) : Array (Nat × Code Bool) :=
  p.placed.filterMap fun (n,_,c) => if c.run ρ then none else some (n,c)

/-- Values of one unknown with which the test holds, a few of them: the nearest on both sides of the present
one, and some that stand in the facts. -/
def Problem.cures (p : Problem) (c : Code Bool) (ρ : Env) (i : Nat) : Array Nat := Id.run do
  let among := p.behind c.uses
  let old := ρ[i]!
  let holds := fun v => c.run (p.derive (ρ.set! i v) (some among))
  let up := (Array.range 18).map fun k => old + 2^(15*k)
  let down := (Array.range 18).filterMap fun k => if 2^(15*k) ≤ old then some (old-2^(15*k)) else none
  let mut out := #[]
  for (vs,above) in [(up,true),(down.push 0,false)] do
    let mut bad := old
    for v in vs do
      if holds v then
        -- the first number that holds, or one near to it
        let mut good := v
        for _ in [0:40] do
          let mid := (bad+good)/2
          if mid = bad || mid = good then break
          if holds mid then good := mid else bad := mid
        unless out.contains good do out := out.push good
        unless out.contains v do out := out.push v
        break
      bad := v
    if above && !out.isEmpty && old = 0 then break
  let known := (p.pools[i]?.getD #[]).foldl (fun vs v => if vs.contains v || v = old then vs else vs.push v) #[]
  for v in known.extract 0 24 do
    if out.size ≥ 6 then break
    if !out.contains v && holds v then out := out.push v
  return out

/-- Changes one unknown after the other until all tests hold, or until no change makes fewer of them fail.
The result has the tests that are left. The first changes help most: one that does not help for a while is the
last, since every change is tested on all facts. -/
def Problem.climb (p : Problem) (start : Env) (rounds : Nat := 40) (patience : Nat := 120) :
    Env × Array (Nat × Code Bool) := Id.run do
  let mut vain := 0
  let mut ρ := p.derive start
  let mut bad := p.broken ρ
  let mut best := (ρ,bad)
  let mut recent : List Nat := []
  for r in [0:rounds] do
    if bad.isEmpty || vain ≥ patience then break
    let mut next : Option (Nat × Nat × Env) := none
    -- one test after the other, until a change of an unknown helps
    for k in [0:min bad.size 4] do
      let (_,c) := bad[(r+k) % bad.size]!
      let behind := p.behind c.uses
      let free := p.order.reverse.filter fun i => behind.contains i && !recent.contains i &&
        match p.sources[i]! with | .free => true | _ => false
      for i in free.extract 0 10 do
        if vain ≥ patience then break
        vain := vain+1
        for v in p.cures c ρ i do
          let ρ' := p.derive (ρ.set! i v)
          vain := vain+1
          let n := (p.broken ρ').size
          if next.all (n < ·.1) then next := some (n,i,ρ')
          if n = 0 then break
        if next.any (·.1 = 0) then break
      if next.any (·.1 < bad.size) then break
    let some (n,i,ρ') := next | break
    ρ := ρ'
    bad := p.broken ρ
    recent := (i :: recent).take 3
    if n < best.2.size then
      best := (ρ,bad)
      vain := 0
  return best

end Refute

/-- At most one fact is left. Another start seldom does better, and the fact may contradict the others. -/
private def single (bad : Array (Nat × Refute.Code Bool)) : Bool := bad.all (·.1 = (bad[0]?.elim 0 (·.1)))

/-- Looks for values that satisfy the facts, or as many of them as it can. -/
def sampled (facts : Array Expr) (p : Refute.Problem) : M Unit := do
  if p.loose || p.atoms.size ≥ Refute.frame || p.order.size < p.atoms.size then return
  let store ← Undecided.store
  let known ← store.get
  -- after a long search without result only the values that it has found are of use
  let (q,models) ← if known.barren then pure (p,p.recall known.samples) else Refute.samples p
  modify ({· with problem := some q, models})
  unless models.isEmpty do return
  let mut best : Option (Refute.Problem × Refute.Env × Array (Nat × Refute.Code Bool)) := none
  -- the results of solvers are the solutions, and if that leaves facts open, numbers above them
  for p in #[p] ++ (if p.bounded.isEmpty then #[] else #[p.released]) do
    let bare := p.without (· < facts.size)
    let old := bare.recall known.samples
    for ρ in if known.barren then old else old.extract 0 2 ++ bare.models 3 60 do
      let new := p.climb ρ (if known.barren then 0 else 40)
      if best.all (new.2.size < ·.2.2.size) then best := some (p,new)
      if single new.2 then break
    if best.any (single ·.2.2) then break
  let some (p,ρ,bad) := best | return
  let left := bad.map (·.1)
  let q := p.without left.contains
  let old := (p.without (· < facts.size)).recall known.samples
  let models := if known.barren then old.filterMap (Refute.valid q) else (q.raised #[ρ]).filterMap (Refute.valid q)
  if Verify.hence.core.steps.get (← getOptions) then
    Verify.say m!"    {models.size} choices of values for all facts but {left.size}"
    for (n,_) in bad do Verify.say m!"      no values with {← Verify.brief (facts[n]?.getD (mkConst ``True))}"
  if models.isEmpty then return
  unless known.barren do
    store.modify fun s => {s with barren := !left.isEmpty, samples := (models.map q.values ++ s.samples).extract 0 48}
  let coming := (left.foldl (fun ns n => if ns.contains n then ns else ns.push n) #[]).filterMap fun n =>
    facts[n]?.map fun e => (e,p.placed.filterMap fun (m,_,c) => if m = n then some c else none)
  modify ({· with problem := some q, models, coming})

/-- From now on the values have to satisfy this fact as well. -/
def arrives (e : Expr) : M Unit := do
  let s ← get
  let some i := s.coming.findIdx? (·.1 == e) | return
  let some p := s.problem | return
  let tests := s.coming[i]!.2
  let q := tests.foldl (·.add ·) p
  let models := tests.foldl (fun ρs c => q.keep c ρs) s.models
  let before := if !models.isEmpty then #[] else if s.models.isEmpty then s.before else s.models
  modify fun s => {s with problem := some q, models, before, coming := s.coming.eraseIdx! i}

end Hence.Core.Tactic
