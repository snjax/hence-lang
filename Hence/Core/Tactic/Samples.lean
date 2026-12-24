import Hence.Core.Tactic.Undecided
import Hence.Core.Tactic.Mend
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
def Problem.recall (p : Problem) (known : Array (Std.HashMap Expr Nat)) : Array Env := Id.run do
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

def Problem.values (p : Problem) (ρ : Env) : Std.HashMap Expr Nat :=
  (Array.range p.atoms.size).foldl (fun m i => m.insert p.atoms[i]! ρ[i]!) {}

/-- Values from a few runs with repair. -/
def Problem.repaired (p : Problem) (count : Nat := 3) (runs : Nat := 8) : BaseIO (Array Env) := do
  let nets := p.groups.map p.net
  let mut out := #[]
  for seed in [0:runs] do
    if out.size ≥ count then break
    if let some ρ ← p.mended nets seed then unless out.contains ρ do out := out.push ρ
  return out

/-- Values that satisfy the facts, those of earlier goals first, and the problem that they solve. The results of
solvers are the solutions if such values are found soon, and otherwise numbers above them. Where hardly any run
finds values, as on a long path, they are repaired. -/
def samples (p : Problem) : MetaM (Problem × Array Env) := do
  if p.loose || p.atoms.size ≥ frame || p.order.size < p.atoms.size then return (p,#[])
  let known ← Undecided.known
  let above := p.released
  let old := p.recall known.samples
  if old.size ≥ 6 then return (p,old)
  let oldAbove := if p.bounded.isEmpty || !old.isEmpty then #[] else above.recall known.samples
  if oldAbove.size ≥ 6 then return (above,oldAbove)
  let finish (q : Problem) (old found : Array Env) : MetaM (Problem × Array Env) := do
    let new := (q.raised found).filter (!old.contains ·)
    Undecided.replace {known with samples := (new.map q.values ++ known.samples).extract 0 48}
    return (q,old ++ new)
  let mut few := none
  for (q,old) in if p.bounded.isEmpty || !old.isEmpty then [(p,old)] else [(p,old),(above,oldAbove)] do
    let found := q.models 6 20
    if found.size ≥ 3 || !old.isEmpty && !found.isEmpty then return ← finish q old found
    unless found.isEmpty && old.isEmpty do few := few <|> some (q,old,found)
  let (q,old) := if p.bounded.isEmpty || !old.isEmpty then (p,old) else (above,oldAbove)
  let found ← q.repaired
  if !found.isEmpty then return ← finish q old found
  if let some (q,old,found) := few then return ← finish q old found
  return (p,#[])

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
