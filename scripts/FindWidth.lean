import Hence.DSL.Property.Ambiguity
import Lean.Data.Json

/- A sample can explain an existing build failure, never reject a package.
   Search and replay both execute the original DSL with the deployer as caller.
   Only scalar equations with a determined result are eligible. -/
namespace Hence.DSL.Diagnostic.Width

abbrev Call := String × List Nat

structure Witness where
  reached : Bool
  prior : Option Call
  before : Guess
  request : Call
  field : String
  value : Nat
  deriving Lean.ToJson

def supported (d : Contract) : Bool :=
  d.valid && Ty.address.fits caller && d.fields.isEmpty && d.addresses.isEmpty && d.relations.isEmpty &&
  !d.transient && 1 ≤ d.scalars.length && d.scalars.length ≤ 8 && d.methods.length ≤ 8

def step (d : Contract) (s : Guess) (m : Method) (args : List Nat) : Option Guess := do
  let read := guess s
  let p ← m.execute {sender := caller, read, args}
  let .success _ := p.result | none
  let after ← d.scalars.mapM fun f => do
    let k := Key.scalar f
    return (f, ← (equation k p.updates).known (read k))
  guard (valid d (guess after))
  return after

def run (d : Contract) (s : Guess) (c : Call) : Option Guess := do
  step d s (← d.method c.1) c.2

def limit (wide : List String) (field : String) : Nat :=
  2^(if field ∈ wide then 512 else 256)

def overflow (wide : List String) (s : Guess) : Option (String × Nat) :=
  s.find? fun (f,v) => v ≥ limit wide f

/-- Re-evaluate just the proposed calls, including the literal constructor.
    For an arbitrary invariant state no claim of reachability is made. -/
def confirms (raw : List Nat) (wide : List String) (w : Witness) : Bool := Id.run do
  let .ok pr := Source.parse raw | return false
  let d := pr.contract
  unless supported d && w.before.map Prod.fst == d.scalars &&
      valid d (guess w.before) && (overflow wide w.before).isNone do return false
  let some boot := step d [] d.initializer [] | return false
  unless (overflow wide boot).isNone do return false
  if w.reached then
    let expected := match w.prior with
      | none => some boot
      | some c => run d boot c
    unless expected == some w.before do return false
  else if w.prior.isSome then return false
  let some after := run d w.before w.request | return false
  return overflow wide after == some (w.field, w.value)

def samples (m : Method) : List Call := Id.run do
  let n := m.inputs.length
  unless n ≤ 4 && m.inputs.all (· == .uint) && m.body.any (fun r => match r.clause with
    | .write .. => true
    | _ => false) do return []
  let ones := List.replicate n 1
  let last := 2^256 - 1
  let args := [List.replicate n last, ones, List.replicate n 0] ++
    (List.range n).map fun i => ones.set i last
  return args.eraseDups.map fun xs => (m.name, xs)

/-- Try at most 56 calls per state and three successful one-call prefixes.
    Check actual deployment paths before considering arbitrary states. -/
def search (d : Contract) (wide : List String) : Option Witness := do
  guard (supported d)
  let boot ← step d [] d.initializer []
  guard (overflow wide boot).isNone
  let calls := d.methods.flatMap samples
  let mut states := []
  for c in calls do
    let some after := run d boot c | continue
    if let some (f,v) := overflow wide after then return ⟨true, none, boot, c, f, v⟩
    if states.length < 3 && after != boot && !states.any (fun p => p.2 == after) then
      states := (some c, after) :: states
  for atLimit in [false, true] do
    let s := d.scalars.map fun f => (f, if atLimit then limit wide f - 1 else 1)
    if valid d (guess s) then states := (none, s) :: states
  for (prior, s) in states.reverse do
    for c in calls do
      let some after := run d s c | continue
      if let some (f,v) := overflow wide after then return ⟨prior.isSome, prior, s, c, f, v⟩
  none

end Hence.DSL.Diagnostic.Width

def main (paths : List String) : IO Unit := do
  let path :: wide := paths | throw (IO.userError "expected a DSL file")
  let raw := (← IO.FS.readBinFile path).data.toList.map UInt8.toNat
  let .ok p := Hence.DSL.Source.parse raw | throw (IO.userError "invalid DSL")
  IO.println (Lean.toJson (Hence.DSL.Diagnostic.Width.search p.contract wide)).compress
