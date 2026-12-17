import FormalEVM.DSL.Service.Semantics

/-! Finite-support evaluation of the relational DSL. The book starts empty,
contains at most one entry per key, and keeps zero writes for storage checks.
Every simultaneous update is grouped by evaluated key before choosing values.
Only one free coordinate per conservation equation is inferred. Fail closed
on other systems, including universal predicates without a finite checker. -/
namespace FormalEVM.IR.Auto.Batch.ServiceState
open DSL

abbrev Book := List (Key × Nat)

def read (s : Book) : State := fun k => (s.lookup k).getD 0

private def set (s : Book) (k : Key) (v : Nat) : Book :=
  (k,v) :: s.filter (·.1 != k)

private def sum (s : Book) (name : String) : Nat :=
  s.foldl (fun n p => match p.1 with
    | .field f _ => if f == name then n + p.2 else n
    | _ => n) 0

def validate (c : Contract) (a : Ambient) (s : Book) : Except String Unit := do
  let ctx : Context := {read := a.inject (read s)}
  for name in c.addresses do
    unless Ty.address.fits (ctx.read (.scalar name)) do throw s!"invalid address {name}"
  for i in c.invariants do
    match i with
    | .holds p => unless p.eval ctx == some 1 do throw "predicate invariant"
    | .sum f total =>
      unless total.eval ctx == some (sum s f) do throw s!"sum invariant on {f}"
    | .every .. => throw "universal invariant requires a checker"

private def writable : Key → Bool
  | .scalar name => !["$balance","$value","$self","$timestamp"].contains name
  | .field _ a => Ty.address.fits a
  | .relation _ a b => Ty.address.fits a && Ty.address.fits b

/-- Infer a missing base by conservation of a field. Validate the complete
result after solving, including constraints, credits to the same owner and
the possibility that the total itself has changed. -/
def solve (c : Contract) (a : Ambient) (s : Book) (us : List Update) :
    Except String Book := do
  let mut next := s
  let mut free : List (String × Key × Equation) := []
  for k in (us.map Update.target).eraseDups do
    unless writable k do throw "invalid write key"
    let eq := equation k us
    if eq.bases == [none] then
      let .field f _ := k | throw "no field total for unknown"
      if free.any (·.1 == f) then throw s!"multiple unknowns in {f}"
      free := (f,k,eq) :: free
      next := set next k 0
    else
      let some n := eq.known (read s k) | throw "unresolved assignment"
      next := set next k n
  for (f,k,eq) in free do
    let totals := c.invariants.filterMap fun i => match i with
      | .sum name e => if name == f then some e else none
      | _ => none
    let total :: _ := totals | throw s!"missing sum invariant on {f}"
    let some n := total.eval {read := a.inject (read next)} | throw "undefined sum"
    let rest := sum next f
    if n < rest + eq.plus then throw s!"infeasible sum on {f}"
    let finish := n - rest
    for (args,p) in eq.constraints do
      unless p.eval {args := finish :: args} == some 1 do throw "unsatisfied constraint"
    next := set next k finish
  validate c a next
  return next

end FormalEVM.IR.Auto.Batch.ServiceState
