import Hence.DSL.Property.Ambiguity
import Lean.Data.Json

namespace Hence.DSL.Diagnostic

def vectors : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (vectors n).flatMap fun tail => [0,1,2].map (· :: tail)

/-- Bound the Cartesian product before constructing it. -/
def proposals (s : State) : List String → List Guess
  | [] => [[]]
  | f :: fs =>
    let near := s (.scalar f)
    let rest := proposals s fs
    ([0,1,2,3,4,near-1,near,near+1].eraseDups.mergeSort).flatMap fun v =>
      rest.map ((f,v) :: ·)

abbrev Pair := String × List Nat × String × Guess × Guess
abbrev Row := String × List Nat × Guess

/-- The first empty sample is a hypothesis for the arithmetic prover.
    It cannot establish impossibility on its own. -/
def report (d : Contract) : Option Pair × Option Row := Id.run do
  let some init := d.initializer.execute {sender := caller} | return (none, none)
  unless init.result == .success 0 && accepts d init empty [] do return (none, none)
  let s := propose init empty []
  let mut missing := none
  for m in d.methods do
    unless m.inputs.length ≤ 4 && m.body.any (fun r => match r.clause with
      | .write _ .unknown => true
      | _ => false) do continue
    for args in ((vectors m.inputs.length).mergeSort fun a b => a.sum ≤ b.sum) do
      let some p := m.execute {sender := caller, read := s, args} | continue
      let .success _ := p.result | continue
      let fields := (p.updates.filterMap fun
        | .unknown (.scalar f) => some f
        | _ => none).eraseDups
      unless 1 ≤ fields.length && fields.length ≤ 2 do continue
      let mut found : Option Guess := none
      for vs in proposals s fields do
        if accepts d p s vs then
          match found with
          | none => found := some vs
          | some prev =>
            if let some f := fields.find? fun f => prev.lookup f != vs.lookup f then
              return (some (m.name,args,f,prev,vs), none)
      if found.isNone && missing.isNone && !d.invariants.isEmpty then
        let fixed := d.scalars.filterMap fun f => do
          let k := Key.scalar f
          return (f, ← (equation k p.updates).known (s k))
        missing := some (m.name,args,fixed)
  return (none,missing)

end Hence.DSL.Diagnostic

def main (paths : List String) : IO Unit := do
  for path in paths do
    let raw := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
    let .ok p := Hence.DSL.Source.parse raw | throw (IO.userError "invalid DSL")
    IO.println (Lean.toJson (Hence.DSL.Diagnostic.report p.contract)).compress
