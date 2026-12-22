import Hence.DSL.Property.Ambiguity
import Lean.Data.Json

namespace Hence.DSL.Diagnostic

def vectors : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (vectors n).flatMap fun tail => [0,1,2].map (· :: tail)

def orderedArgs (m : Method) : List (List Nat) :=
  (vectors m.inputs.length).mergeSort fun a b => a.sum ≤ b.sum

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

def implicitWrite (m : Method) : Bool :=
  m.inputs.length ≤ 4 && m.body.any fun r => match r.clause with
    | .write _ .unknown => true
    | _ => false

/-- The first empty sample is a hypothesis for the arithmetic prover.
    It cannot establish impossibility on its own. -/
def reportAt (d : Contract) (s : State) : Option Pair × Option Row := Id.run do
  let mut missing := none
  for m in d.methods do
    unless implicitWrite m do continue
    for args in orderedArgs m do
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

/-- Prefer a direct witness. If none is found, try at most 48 setup calls
    and visit at most three new scalar states. Replaying a hit checks the
    entire path against the original source independently of these bounds. -/
def report (d : Contract) : Option Pair × Option Row × Prior := Id.run do
  unless d.methods.any implicitWrite do return (none,none,none)
  let some boot := starting d none | return (none, none, none)
  let (pair,missing) := reportAt d boot
  if pair.isSome || missing.isSome then return (pair,missing,none)
  unless d.fields.isEmpty && d.addresses.isEmpty && d.relations.isEmpty && !d.transient &&
      1 ≤ d.scalars.length && d.scalars.length ≤ 8 && d.methods.length ≤ 8 do
    return (none,none,none)
  let values := fun (s : State) => d.scalars.map fun f => s (.scalar f)
  let mut seen := [values boot]
  for m in d.methods do
    unless m.inputs.length ≤ 4 && m.body.any (fun r => match r.clause with
      | .write .. => true
      | _ => false) do continue
    let attempts := (orderedArgs m).take 5 ++ [List.replicate m.inputs.length 1]
    for args in attempts.eraseDups do
      let some s := advance d m boot args | continue
      let key := values s
      if key ∈ seen then continue
      seen := key :: seen
      let (p,gap) := reportAt d s
      if p.isSome || gap.isSome then return (p,gap,some (m.name,args))
      if seen.length == 4 then return (none,none,none)
  return (none,none,none)

end Hence.DSL.Diagnostic

def main (paths : List String) : IO Unit := do
  for path in paths do
    let raw := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
    let .ok p := Hence.DSL.Source.parse raw | throw (IO.userError "invalid DSL")
    let (pair,missing,prior) := Hence.DSL.Diagnostic.report p.contract
    IO.println (Lean.Json.arr #[Lean.toJson pair, Lean.toJson missing, Lean.toJson prior]).compress
