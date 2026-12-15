import FormalEVM.DSL.Source.Factory

/-! Run with `lake env lean --run tests/SourceStorage.lean`. -/
open FormalEVM.DSL

private def bytes (s : String) : List Nat := s.toUTF8.data.toList.map UInt8.toNat
private def top : Nat := 2^256 - 1

private def readOk {α : Type} (p : Except String α) : IO α :=
  match p with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

private def parse (body : String) : IO Contract := do
  return (← readOk (Source.parse (bytes ("contract C { " ++ body ++ " }")))).contract

private def method (c : Contract) (name : String) : IO Method := do
  let some m := c.method name | throw (IO.userError ("no method " ++ name))
  return m

private def run (m : Method) (expected : Result) (args : List Nat := []) (balance := 0)
    (static := false) : IO Plan := do
  let ctx : Context := {args, static, read := fun k => if k == .scalar "total" then balance else 0}
  let some p := m.execute ctx | throw (IO.userError ("missing plan for " ++ m.name))
  unless p.result == expected do
    throw (IO.userError s!"{m.name} expected {repr expected}, got {repr p.result}")
  return p

private def insist (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

private def counters : IO Unit := do
  let source := "state total: uint256 external increase(n: Nat) { total += n }"
  let c ← parse source
  let inc ← method c "increase"
  let wide ← method (← parse (source.replace "uint256" "Nat")) "increase"
  let write := Rule.mk [] (.write (.scalar "total") (.credit (.arg 0)))
  let bound := Rule.mk [] (.check (.sub (.lit top) (.add (.scalar "total") (.arg 0))))
  insist (inc.body == [write,bound] && wide.body == [write] &&
      inc.toSignature == wide.toSignature && c.invariants.isEmpty) "wrong lowering"
  let _ ← run inc (.success 0) [1] (top-1)
  let _ ← run inc (.failure .empty) [1] top
  let _ ← run inc (.failure .staticViolation) [1] top true
  let _ ← run wide (.success 0) [1] top
  let _ ← run wide (.failure .empty) [top+1]

private def construction : IO Unit := do
  let c ← parse "state total: uint256 const start = 2^256 - 1 constructor() { total = start }"
  insist (c.creation == [⟨[],.write (.scalar "total") (.assign (.lit top))⟩])
    "unnecessary check on constant"
  let _ ← run c.initializer (.success 0)
  let bad ← parse "state total: uint256 constructor() { total = 2^256 }"
  let _ ← run bad.initializer (.failure .empty)
  let factory := fun rhs => readOk (Source.Factory.parse (bytes ("contract C { state total: uint256
      constructor(n: Nat) { total = " ++ rhs ++ " } external inc() { total += 1 } }")))
  let ok ← factory "n"
  insist (ok.entry.body == [⟨[],.write (.scalar "total") (.assign (.arg 0))⟩])
    "unnecessary check on ABI argument"
  let _ ← run ok.entry (.success 0) [top]
  let _ ← run ok.entry (.failure .empty) [top+1]
  let _ ← run (← method ok.program.contract "inc") (.failure .empty) [] top
  let _ ← run (← factory "n + 1").entry (.failure .empty) [top]

def main : IO Unit := do
  counters
  construction
  IO.println "Scalar checked-storage tests passed"
