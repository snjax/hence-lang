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


private def simultaneous : IO Unit := do
  let c ← parse "state total, other: uint256 state unrestricted: Nat
    external cancel(n: Nat) { total += n total -= n }
    external wide(n: Nat) { let v = total + n total = v / 2 }
    external base(n: Nat) { total += n total = 2^256 total -= 1 }
    external mix() { total = other other = total unrestricted = 2^256 }
    external pay(x: Nat, y: Nat) { total += y total -= x total -= x total += 1 }"
  let _ ← run (← method c "cancel") (.success 0) [top] top
  let _ ← run (← method c "cancel") (.failure .empty) [1] 0
  let _ ← run (← method c "wide") (.success 0) [top] top
  let _ ← run (← method c "base") (.success 0) [0] top
  let _ ← run (← method c "base") (.failure .empty) [1] top
  let p ← run (← method c "mix") (.success 0) [] top
  insist (p.updates == [.assign (.scalar "total") 0, .assign (.scalar "other") top,
    .assign (.scalar "unrestricted") (top+1)]) "lost the entry snapshot or changed Nat"
  let pay ← method c "pay"
  insist (pay.body.length == 5) "expected one range check for the complete equation"
  for b in [0,1,2,top-1,top] do
    for x in [0,1,top/2,top] do
      for y in [0,1,top-1,top] do
        let final := b - 2*x + y + 1
        let p ← run pay (if 2*x ≤ b ∧ final ≤ top then .success 0 else .failure .empty) [x,y] b
        let known := (equation (.scalar "total") p.updates).known b
        insist (known == if 2*x ≤ b then some final else none) "equation differs"

private def guards : IO Unit := do
  let c ← parse "state total: uint256 error Denied(Nat) event Updated(Nat)
    external skip(n: Nat) { if n != 0 { total += n } }
    external enter(n: Nat) { require n != 0 else Denied(n) total += n emit Updated(n) }
    external late(n: Nat) { emit Updated(n) total += n require n != 1 else Denied(n) }"
  let skip ← method c "skip"
  let p ← run skip (.success 0) [0] top true
  insist p.updates.isEmpty "inactive update"
  let _ ← run skip (.failure .staticViolation) [1] top true
  let _ ← run skip (.failure .empty) [1] top
  let enter ← method c "enter"
  let _ ← run enter (.failure (.typed "Denied" [0])) [0] top true
  let _ ← run enter (.failure .staticViolation) [1] top true
  let failed ← run enter (.failure .empty) [1] top
  insist failed.trace.isEmpty "executed an effect after overflow"
  let ok ← run enter (.success 0) [1] (top-1)
  insist (ok.toOutcome.logs == [("Updated",[1])]) "missing event"
  let late ← method c "late"
  let _ ← run late (.failure (.typed "Denied" [1])) [1] 0
  let p ← run late (.failure .empty) [1] top
  insist (p.trace == [.log "Updated" [1]] && p.toOutcome.logs.isEmpty) "rollback"

private def scope : IO Unit := do
  let c ← parse "state total: uint256 state other: Nat
    transition add(slot: storage Nat, amount: Nat) { slot += amount }
    external charge(n: Nat) = add(total,n)
    external raw() = add(other,2^256)"
  let _ ← run (← method c "charge") (.failure .empty) [1] top
  let _ ← run (← method c "raw") (.success 0)
  let base := bytes "contract Base { state total: uint256 external inc() { total += 1 } }"
  let child := bytes "contract Child extends Base { external gain() { total += 1 } }"
  let d ← readOk (Source.parse child {base := some base})
  for key in ["inc","gain"] do
    let m ← method d.contract key
    insist (m.body.length == 2) "inherited check omitted or duplicated"
    let _ ← run m (.failure .empty) [] top
  insist (Source.parse base {ambient := true}).toOption.isNone "unsupported ambient declaration"
  insist (Source.parse child {ambient := true, base := some base}).toOption.isNone
    "unsupported ambient extension"
  for body in ["state total, total: uint256", "state total: uint128", "state total: uint256
        external f(n: uint256) { total = n }", "state total: uint256 external f() { total = ? }",
      "state total: uint256 external f() { total = 1 total = 2 }", "state total: uint256
        external f(n: Nat) { total += 1 if n != 0 { total -= 1 } }"] do
    insist (Source.parse (bytes ("contract C { " ++ body ++ " }"))).toOption.isNone body

private def budget : IO Unit := do
  let defs := "formula d0(x: Nat) = x " ++ String.join ((List.range 9).map fun k =>
    s!"formula d{k+1}(x: Nat) = d{k}(x) + d{k}(x) ")
  let methods := String.join ((List.range 80).map fun k =>
    s!"external f{k}(x: Nat) " ++ "{ total = d9(x) } ")
  let _ ← parse ("state total: Nat " ++ defs ++ methods)
  match Source.parse (bytes ("contract C { state total: uint256 " ++ defs ++ methods ++ " }")) with
  | .error "expanded contract exceeds 131072 work units" => pure ()
  | .error msg => throw (IO.userError msg)
  | .ok _ => throw (IO.userError "generated checks bypassed the shared work limit")

def main : IO Unit := do
  counters
  construction
  simultaneous
  guards
  scope
  budget
  IO.println "Scalar checked-storage tests passed"
