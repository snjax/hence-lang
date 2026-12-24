import Hence.Core.Tactic.Undecided
import Hence.Core.Tactic.Model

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

/-- Values that satisfy the facts, those of earlier goals first, and the problem that they solve. The results of
solvers are the solutions if such values are found soon, and otherwise numbers above them. -/
def samples (p : Problem) : MetaM (Problem × Array Env) := do
  if p.loose || p.atoms.size ≥ frame || p.order.size < p.atoms.size then return (p,#[])
  let known ← Undecided.known
  let above := p.released
  let old := p.recall known.samples
  if old.size ≥ 6 then return (p,old)
  let oldAbove := if p.bounded.isEmpty || !old.isEmpty then #[] else above.recall known.samples
  if oldAbove.size ≥ 6 then return (above,oldAbove)
  let runs := if p.bounded.isEmpty || !old.isEmpty then [(p,old,0,200)]
    else if !oldAbove.isEmpty then [(above,oldAbove,0,200)]
    else [(p,old,0,20),(above,oldAbove,0,200),(p,old,20,180)]
  for (q,old,start,count) in runs do
    let new := (q.raised (q.models 6 count start)).filter (!old.contains ·)
    unless old.isEmpty && new.isEmpty do
      Undecided.replace {known with samples := (new.map q.values ++ known.samples).extract 0 48}
      return (q,old ++ new)
  return (p,#[])

end Refute
end Hence.Core.Tactic
