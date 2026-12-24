import Hence.Core.Tactic.Undecided
import Hence.Core.Tactic.Model
import Hence.Core.Tactic.Report

/-!
Sample values for the facts of a goal, shared by the goals of one path.

A comparison that is false for some values that satisfy the facts needs no proof attempt. To find such values
takes long, and the goals of one path have most of their facts in common. So the values that were found are
kept as values of terms. The next goal computes from them what its definitions say, tests all of its own facts,
and searches only if too few are left.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Refute

/-- The kept values that satisfy the facts of this problem. An unknown that had no value yet gets one. -/
def Problem.recall (p : Problem) (known : Array (ExprMap Nat)) : Array Env := Id.run do
  let mut out := #[]
  for values in known do
    let mut ρ : Env := Array.replicate (frame+4) 0
    for i in [0:p.atoms.size] do ρ := ρ.set! i (values.getD p.atoms[i]! 0)
    let new := (Array.range p.order.size).filter fun k => !values.contains p.atoms[p.order[k]!]!
    -- values from another path say nothing here
    if 2*new.size > p.order.size then continue
    let some ρ' := (valid p ρ).orElse fun _ => if new.isEmpty then none else
      (attemptGroup p new ρ 0 true).bind (valid p) | continue
    unless out.contains ρ' do out := out.push ρ'
  return out

def Problem.values (p : Problem) (ρ : Env) : ExprMap Nat :=
  (Array.range p.atoms.size).foldl (fun m i => m.insert p.atoms[i]! ρ[i]!) {}

/-- Values that satisfy the facts, those of earlier goals first, and the problem that they solve. The results of
solvers are the solutions if such values are found soon, and otherwise numbers above them. Values only save time, so
the search for them ends after a fixed effort. -/
def samples (p : Problem) : MetaM (Problem × Array Env) := do
  if p.loose || p.atoms.size ≥ frame || p.order.size < p.atoms.size then return (p,#[])
  let store ← Undecided.store
  let known ← store.get
  let above := p.released
  let facts := p.facts.map (·.1)
  if let some (_,_,up,out) := known.searches.find? fun (atoms,fs,_) => atoms == p.atoms && fs == facts then
    return (if up then above else p,out)
  let done (up : Bool) (new out : Array Env) : MetaM (Problem × Array Env) := do
    let q := if up then above else p
    store.modify fun s => {s with
      samples := (new.map q.values ++ s.samples).extract 0 48
      searches := s.searches.push (p.atoms,facts,up,out)}
    return (q,out)
  let old := p.recall known.samples
  if old.size ≥ 6 then return (p,old)
  let oldAbove := if p.bounded.isEmpty || !old.isEmpty then #[] else above.recall known.samples
  if oldAbove.size ≥ 6 then return (above,oldAbove)
  let runs := if p.bounded.isEmpty || !old.isEmpty then [(false,old,0,200)]
    else if !oldAbove.isEmpty then [(true,oldAbove,0,200)]
    else [(false,old,0,20),(true,oldAbove,0,200),(false,old,20,180)]
  let stop := (← IO.getNumHeartbeats) + 15000000
  for (up,old,start,count) in runs do
    let q := if up then above else p
    let new := (q.raised (← q.modelsWithin stop 6 count start)).filter (!old.contains ·)
    unless old.isEmpty && new.isEmpty do
      return ← done up new (old ++ new)
  done false #[] #[]

/-- Why there are no values for these facts: a fact that cannot be evaluated, or the unknowns at which most
runs end, each with the conditions that the last value did not satisfy. -/
def Problem.obstacle (p : Problem) (runs : Nat := 60) : MetaM MessageData := do
  if p.loose then
    let facts ← p.dropped.toList.mapM Verify.brief
    return m!"not evaluated: {facts.length} facts{facts.foldl (fun m f => m ++ m!"\n      {f}") m!""}"
  if p.atoms.size ≥ frame then return m!"{p.atoms.size} unknowns"
  if p.order.size < p.atoms.size then return m!"{p.atoms.size-p.order.size} unknowns are defined by each other"
  let defined (k : Nat) := match p.sources[p.order[k]!]! with | .free => false | _ => true
  let mut ends : Array (Nat × Nat × Nat × Env) := #[]
  for group in p.groups do
    for seed in [0:runs] do
      if let .error (start,ρ) := attemptUntil p group (Array.replicate (frame+4) 0) seed false then
        -- the condition may be one on a word that is computed from the unknown
        let mut (k,ρ) := (start,ρ)
        if p.tests[k]!.all (·.run ρ) then
          for l in (group.filter (start < ·)).takeWhile defined do
            k := l
            let some v := p.sources[p.order[l]!]!.pick ρ | break
            ρ := ρ.set! p.order[l]! v
            unless p.tests[l]!.all (·.run ρ) do break
        match ends.findIdx? fun (l,m,_) => l = k && m = start with
        | some i => ends := ends.modify i fun (k,l,n,ρ) => (k,l,n+1,ρ)
        | none => ends := ends.push (k,start,1,ρ)
  let mut out := m!"{p.order.size} unknowns, groups {p.groups.map (·.size)}, {runs} runs each"
  let name (k : Nat) := p.atoms[p.order[k]!]!
  for (k,start,n,ρ) in (ends.qsort fun a b => a.2.2.1 > b.2.2.1).extract 0 8 do
    let kind := match p.sources[p.order[k]!]! with | .free => "free" | .value _ => "computed" | .best .. => "best"
    out := out ++ m!"\n      {n} runs end at place {start}, {name start} = {ρ[p.order[start]!]!}, with place {k}, {name k} ({kind}) = {ρ[p.order[k]!]!}"
    let done := p.order.extract 0 (k+1)
    for (h,c) in (p.facts.filter fun (_,c) => c.uses.contains p.order[k]! && c.uses.all done.contains && !c.run ρ).toList.take 3 do
      let values := c.uses.toList.filterMap fun j => (p.atoms[j]?).map fun (a : Expr) => m!"{a} = {ρ[j]!}"
      out := out ++ m!"\n        {← Verify.brief h}\n          for {MessageData.joinSep values ", "}"
  return out

end Refute
end Hence.Core.Tactic
