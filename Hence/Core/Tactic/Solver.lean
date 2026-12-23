import Hence.Core.Tactic.Model
import Std.Sync.Mutex

/-!
Linear conditions decided by Z3.

A query is a closed statement about all values of some natural numbers. When Z3 finds no
counterexample, the statement becomes an axiom of the certificate, and the report names it. The
translation below is trusted, so it reads only the operations that it lists, with their standard
instances. Everything else is no query.
-/
namespace Hence.Core.Tactic.Solver
open Lean Meta

inductive Answer where
  /-- No values contradict the statement. -/
  | proved
  /-- Some values do. -/
  | refuted
  | unknown
  deriving BEq, Inhabited

/-- What the variables of the enclosing binders are called. A hypothesis has no name. -/
private abbrev Scope := List (Option String)

private abbrev Read := OptionT MetaM

private def standard (e : Expr) (f : Name) (args : Nat) : Read Unit := do
  let op := e.stripArgsN args
  if op.hasLooseBVars || op.hasFVar || op.hasMVar then failure
  let plain := mkConst f
  guard (← withReducibleAndInstances <| isDefEqGuarded op plain)

mutual
private partial def number (scope : Scope) (e : Expr) : Read String := do
  if let some n := lit? e then
    if e.isAppOfArity ``OfNat.ofNat 3 then
      guard (e.getArg! 0 |>.isConstOf ``Nat)
      guard (← withReducibleAndInstances <| isDefEqGuarded e (mkRawNatLit n))
    return toString n
  let two (a b : Expr) (k : String → String → String) : Read String := do
    let s := k (← number scope a) (← number scope b)
    guard (s.utf8ByteSize < 60000)
    return s
  let quotient (f : Name) (a b : Expr) (op : String) : Read String := do
    standard e f 2
    let some k := lit? b | failure
    guard (k > 0)
    two a b fun a b => s!"({op} {a} {b})"
  match e with
  | .bvar i =>
    let some (some v) := scope[i]? | failure
    return v
  | .mdata _ a => number scope a
  | .app (.app (.const ``EVM.flag _) p) _ => return s!"(ite {← formula scope p} 1 0)"
  | .app (.app (.app (.app (.app (.const ``ite _) t) p) _) a) b =>
    guard (t.isConstOf ``Nat)
    let p ← formula scope p
    two a b fun a b => s!"(ite {p} {a} {b})"
  | _ =>
    if let some (a,b) := bin? e ``HAdd.hAdd then
      standard e ``Nat.add 2; two a b fun a b => s!"(+ {a} {b})"
    else if let some (a,b) := bin? e ``HSub.hSub then
      standard e ``Nat.sub 2; two a b fun a b => s!"(ite (<= {b} {a}) (- {a} {b}) 0)"
    else if let some (a,b) := bin? e ``HMul.hMul then
      standard e ``Nat.mul 2
      guard ((lit? a).isSome || (lit? b).isSome)
      two a b fun a b => s!"(* {a} {b})"
    else if let some (a,b) := bin? e ``HDiv.hDiv then quotient ``Nat.div a b "div"
    else if let some (a,b) := bin? e ``HMod.hMod then quotient ``Nat.mod a b "mod"
    else failure

private partial def formula (scope : Scope) (e : Expr) : Read String := do
  let two (op : String) (a b : Expr) : Read String := do
    return s!"({op} {← formula scope a} {← formula scope b})"
  match e with
  | .const ``True _ => return "true"
  | .const ``False _ => return "false"
  | .mdata _ a => formula scope a
  | .app (.const ``Not _) a => return s!"(not {← formula scope a})"
  | .app (.app (.const ``And _) a) b => two "and" a b
  | .app (.app (.const ``Or _) a) b => two "or" a b
  | .app (.app (.const ``Iff _) a) b => two "=" a b
  | .app (.app (.app (.const ``Ne _) t) a) b =>
    guard (t.isConstOf ``Nat)
    return s!"(not (= {← number scope a} {← number scope b}))"
  | .forallE _ a b _ =>
    if a.isConstOf ``Nat then failure
    return s!"(=> {← formula scope a} {← formula (none :: scope) b})"
  | _ =>
    if let some (a,b) := eq? e then return s!"(= {← number scope a} {← number scope b})"
    if let some (a,b) := rel? e ``LE.le then
      standard e ``Nat.le 2; return s!"(<= {← number scope a} {← number scope b})"
    if let some (a,b) := rel? e ``LT.lt then
      standard e ``Nat.lt 2; return s!"(< {← number scope a} {← number scope b})"
    failure
end

/-- The negation of a statement `∀ v …, fact → … → target`. The flag says that every fact is there:
a fact that cannot be read is left out, which only makes the statement harder. -/
private partial def query (e : Expr) (scope : Scope := []) (vars : Nat := 0) (acc : Array String := #[])
    (whole := true) : Read (String × Bool) := do
  match e with
  | .forallE _ a b _ =>
    if a.isConstOf ``Nat then
      let v := s!"v{vars}"
      query b (some v :: scope) (vars+1) (acc.push s!"(declare-const {v} Int)(assert (<= 0 {v}))") whole
    else
      match ← (liftM (formula scope a).run : Read (Option String)) with
      | some s => query b (none :: scope) vars (acc.push s!"(assert {s})") whole
      | none => query b (none :: scope) vars acc false
  | _ =>
    let s := String.join (acc.push s!"(assert (not {← formula scope e}))").toList
    guard (s.utf8ByteSize < 120000)
    return (s,whole)

private abbrev Server := IO.Process.Child {stdin := .piped, stdout := .piped, stderr := .null}

private structure Session where
  server : Option Server := none
  /-- Starting the solver has failed: it is not installed. -/
  absent : Bool := false
  known : Std.HashMap String Answer := {}
  /-- Statements that the solver has proved in this run, by the name of their axiom. -/
  proved : NameMap Expr := {}
  deriving Inhabited

initialize session : IO.Ref Session ← IO.mkRef {}
initialize lock : Std.BaseMutex ← Std.BaseMutex.new

/-- One question at a time: the answers come back in order. -/
private def exclusive {α : Type} (k : StateRefT Session BaseIO α) : BaseIO α := do
  lock.lock
  let (a,s) ← k.run (← session.get)
  session.set s
  lock.unlock
  return a

private def send (text : String) : StateRefT Session BaseIO Answer := do
  if let some a := (← get).known[text]? then return a
  let ask : StateRefT Session IO Answer := do
    if (← get).absent then return .unknown
    let server ← match (← get).server with
      | some s => pure s
      | none =>
        let cmd := (← IO.getEnv "HENCE_SOLVER_PYTHON").getD "python3"
        let s ← IO.Process.spawn {cmd, args := #["scripts/solver_server.py"], stdin := .piped, stdout := .piped, stderr := .null}
        modify ({· with server := some s})
        s.stdin.putStrLn "(assert true)"; s.stdin.flush
        if (← s.stdout.getLine) != "sat\n" then
          modify ({· with absent := true})
          return .unknown
        pure s
    server.stdin.putStrLn text; server.stdin.flush
    match ← server.stdout.getLine with
    | "unsat\n" => return .proved
    | "sat\n" => return .refuted
    | "unknown\n" => return .unknown
    | _ => modify ({· with server := none}); return .unknown
  let s ← get
  match ← (ask.run s).toBaseIO with
  | .ok (a,s) => set {s with known := s.known.insert text a}; return a
  | .error _ => set {s with server := none, absent := s.server.isNone}; return .unknown

/-- Whether a solver has proved the statement of this axiom in the present run. -/
def justified (name : Name) : CoreM Bool := do
  let some type := (← session.get).proved.find? name | return false
  let some info := (← getEnv).find? name | return false
  return info.type == type

private def declare_ (name : Name) (type : Expr) : CoreM Unit :=
  withOptions (Elab.async.set · false) <|
    addDecl (.axiomDecl {name, levelParams := [], type, isUnsafe := false})

/-- Adds the axioms of a proof that a rollback of the environment has removed. -/
def restore (proof : Expr) : CoreM Unit := do
  for c in proof.getUsedConstants do
    if (← getEnv).contains c then continue
    if let some type := (← session.get).proved.find? c then declare_ c type

/-- Asks about a closed statement. A proof is an axiom with this statement. -/
def decide (statement : Expr) : MetaM (Answer × Option Expr) := do
  if statement.hasFVar || statement.hasMVar || statement.hasLooseBVars || statement.hasLevelParam then
    return (.unknown,none)
  let some (text,whole) ← (query statement).run | return (.unknown,none)
  match ← exclusive (send text) with
  | .proved =>
    -- inside a theorem Lean accepts only names under its own
    let name := (← getEnv).asyncPrefix?.getD `Hence.Core ++ `_z3 ++ .mkSimple s!"q{hash text}_{hash statement}"
    unless (← getEnv).contains name do declare_ name statement
    exclusive <| modify fun s => {s with proved := s.proved.insert name statement}
    unless ← justified name do return (.unknown,none)
    return (.proved,some (mkConst name))
  | .refuted => return (if whole then .refuted else .unknown,none)
  | .unknown => return (.unknown,none)

end Hence.Core.Tactic.Solver
