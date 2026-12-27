import Hence.Core.Tactic.Model
import Hence.Core.Tactic.Report
import Hence.Core.Tactic.Undecided

/-!
Linear conditions decided by Z3 or cvc5, and small ones with products of unknowns.

A query is a closed statement about all values of some natural numbers. When one of them finds no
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

/-- The flag allows products of unknowns. -/
private abbrev Read := ReaderT Bool (OptionT MetaM)

/-- The operations of numbers as Lean writes them, with the functions that they are. A node of a statement is
compared with these terms first, since unification for each node took half of the time of a hard goal. -/
private def usual : List (Name × Expr) :=
  let nat := mkConst ``Nat
  let two (f g : Name) (i : Expr) := mkApp4 (mkConst f [0,0,0]) nat nat nat (mkApp2 (mkConst g [0]) nat i)
  [(``Nat.add,two ``HAdd.hAdd ``instHAdd (mkConst ``instAddNat)),(``Nat.sub,two ``HSub.hSub ``instHSub (mkConst ``instSubNat)),
    (``Nat.mul,two ``HMul.hMul ``instHMul (mkConst ``instMulNat)),(``Nat.div,two ``HDiv.hDiv ``instHDiv (mkConst ``Nat.instDiv)),
    (``Nat.mod,two ``HMod.hMod ``instHMod (mkConst ``Nat.instMod)),(``Nat.le,mkApp2 (mkConst ``LE.le [0]) nat (mkConst ``instLENat)),
    (``Nat.lt,mkApp2 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat))]

-- that they are these functions
run_meta for (f,op) in usual do
  unless ← isDefEq op (mkConst f) do throwError "{op} is not {f}"
-- and that Lean writes them so
run_meta for (e,(f,op)) in [← `(fun x : Nat => x+x),← `(fun x : Nat => x-x),← `(fun x : Nat => x*x),← `(fun x : Nat => x/x),
    ← `(fun x : Nat => x%x),← `(fun x : Nat => x ≤ x),← `(fun x : Nat => x < x)].zip usual do
  let e ← Elab.Term.TermElabM.run' <| Elab.Term.elabTermAndSynthesize e none
  unless e.bindingBody!.stripArgsN 2 == op do throwError "{e} does not use {op} for {f}"

private def standard (e : Expr) (f : Name) (args : Nat) : Read Unit := do
  let op := e.stripArgsN args
  if usual.contains (f,op) then return
  if op.hasLooseBVars || op.hasFVar || op.hasMVar then failure
  let plain := mkConst f
  guard (← withReducibleAndInstances <| isDefEqGuarded op plain)

mutual
private partial def number (scope : Scope) (e : Expr) : Read String := do
  if let some n := lit? e then
    if e.isAppOfArity ``OfNat.ofNat 3 then
      guard (e.getArg! 0 |>.isConstOf ``Nat)
      unless e == mkNatLit n do guard (← withReducibleAndInstances <| isDefEqGuarded e (mkRawNatLit n))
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
      guard ((lit? a).isSome || (lit? b).isSome || (← read))
      two a b fun a b => s!"(* {a} {b})"
    else if let some (a,b) := bin? e ``HPow.hPow then
      guard (← read)
      let some k := lit? b | failure
      guard (0 < k && k ≤ 8)
      -- that the literal is this number
      discard <| number scope b
      let op := e.stripArgsN 2
      guard (← withReducibleAndInstances <| isDefEqGuarded op (mkConst ``Nat.pow))
      let s ← number scope a
      return (List.range (k-1)).foldl (fun out _ => s!"(* {s} {out})") s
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
      match ← (fun products => liftM ((formula scope a).run products).run : Read (Option String)) with
      | some s => query b (none :: scope) vars (acc.push s!"(assert {s})") whole
      | none => query b (none :: scope) vars acc false
  | _ =>
    let s := String.join (acc.push s!"(assert (not {← formula scope e}))").toList
    guard (s.utf8ByteSize < 120000)
    return (s,whole)

private abbrev Server := IO.Process.Child {stdin := .piped, stdout := .piped, stderr := .null}

private structure Session where
  /-- Solvers that wait for a question. Every thread that asks takes one. -/
  idle : List Server := []
  /-- Starting the solver has failed: it is not installed. -/
  absent : Bool := false
  /-- How many questions have been put. Each one gets the next number. -/
  asked : Nat := 0
  /-- The answers, and whether the question was hard. -/
  known : Ordered.Map String (Answer × Bool) := {}
  /-- Statements that the solver has proved in this run, by the name of their axiom. -/
  proved : NameMap Expr := {}
  deriving Inhabited

initialize session : IO.Ref Session ← IO.mkRef {}

/-- The Python that runs the solver. -/
private def python : BaseIO String := return (← IO.getEnv "HENCE_SOLVER_PYTHON").getD "python3"

/-- Adds to the report of an open goal that a solver was needed and did not start. Nothing else would
tell this from a goal that no rule closes. -/
def noting (report : MessageData) : BaseIO MessageData := do
  unless (← session.get).absent do return report
  return m!"{report}\nZ3 was needed and did not start with `{← python} scripts/solver_server.py`, so this goal may still \
    have a proof. HENCE_SOLVER_PYTHON names the Python that has Z3 (requirements-solvers.txt)."

/-- Puts one question to a solver. It has to repeat the number of the question in front of its answer. So an answer
to another question, which came late or twice, is none. -/
private def put (server : Server) (text : String) : IO (Option Answer) := do
  let n ← session.modifyGet fun s => (s.asked,{s with asked := s.asked+1})
  server.stdin.putStrLn s!"{n} {text}"; server.stdin.flush
  let said ← server.stdout.getLine
  if said == s!"{n} unsat\n" then return some .proved
  if said == s!"{n} sat\n" then return some .refuted
  if said == s!"{n} unknown\n" then return some .unknown
  return none

/-- The line behind an answer: `easy`, or `hard` if the question went to both solvers. Only the count of hard questions
reads it, and whatever else stands there counts as hard. -/
private def effort (server : Server) : IO String := server.stdout.getLine

private def start : IO (Option Server) := do
  let cmd ← python
  let s ← IO.Process.spawn {cmd, args := #["scripts/solver_server.py"], stdin := .piped, stdout := .piped, stderr := .null}
  unless (← put s "(assert true)") == some .refuted do return none
  discard <| effort s
  return some s

private def send (text : String) : BaseIO (Answer × Bool) := do
  let s ← session.get
  if let some a := s.known[text]? then return a
  if s.absent then return (.unknown,false)
  let free ← session.modifyGet fun s => match s.idle with
    | x :: rest => (some x,{s with idle := rest})
    | [] => (none,s)
  let some server ← (match free with
      | some x => return some x
      | none => do match ← start.toBaseIO with
        | .ok x => return x
        | .error _ => return none : BaseIO (Option Server))
    | session.modify ({· with absent := true}); return (.unknown,false)
  let asked : IO (Option (Answer × String)) := do
    let some a ← put server text | return none
    return some (a,← effort server)
  match ← asked.toBaseIO with
  | .ok (some (a,line)) =>
    let hard := line != "easy\n"
    -- without its second line the solver has ended after the answer, which counts, and gets no further question
    session.modify fun s => {s with
      idle := if hard && line != "hard\n" then s.idle else server :: s.idle, known := s.known.insert text (a,hard)}
    return (a,hard)
  -- This solver has ended, or it has answered something else: it goes, and the next question starts another. The same
  -- question would end that one too, so its answer is kept as unknown. If the clock ended the solver, that can depend on
  -- the load of the machine. It can cost a proof but never make one, since only unsat counts.
  | _ =>
    session.modify fun s => {s with known := s.known.insert text (.unknown,true)}
    return (.unknown,true)

/-- Fails unless a solver answers. Without one the goals that need it stay open, and whoever only counts the open
paths does not learn why. The program is looked for from the directory in which Lean was started. -/
def required : CoreM Unit := do
  if (← send "(assert true)").1 == .refuted then return
  throwError "the engine needs Z3 and cvc5, but `{← python} scripts/solver_server.py` does not answer in \
    {← IO.currentDir}. Start Lean in the root of the repository. HENCE_SOLVER_PYTHON names the Python that has the \
    solvers (requirements-solvers.txt)."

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

/-- Counts a hard question. Heartbeats do not show the time of the solvers, so a path that asks one such question after
another would hardly ever come to its budget. At the limit the path ends: no attempt catches an interruption. Whether
there was an answer does not matter, since that can depend on the machine. A question counts once for each path that asks
it, whichever path was the first. -/
private def charge (text : String) : MetaM Unit := Verify.aside do
  let some store := (← Undecided.known).found | return
  store.modify fun s => {s with hard := s.hard.insert (hash text)}
  if ← Undecided.tired then throwInterruptException

/-- Asks about a closed statement. A proof is an axiom with this statement. With `products` the statement
may multiply unknowns, which the solver only decides for few of them. -/
def decide (statement : Expr) (products := false) : MetaM (Answer × Option Expr) := do
  if statement.hasFVar || statement.hasMVar || statement.hasLooseBVars || statement.hasLevelParam then
    return (.unknown,none)
  let some (text,whole) ← ((query statement).run products).run | return (.unknown,none)
  let text := if products then "products " ++ text else text
  let (said,hard) ← send text
  if hard then charge text
  match said with
  | .proved =>
    -- inside a theorem Lean accepts only names under its own
    let name := (← getEnv).asyncPrefix?.getD `Hence.Core ++ `_z3 ++ .mkSimple s!"q{hash text}_{hash statement}"
    unless (← getEnv).contains name do declare_ name statement
    session.modify fun s => {s with proved := s.proved.insert name statement}
    unless ← justified name do return (.unknown,none)
    return (.proved,some (mkConst name))
  | .refuted => return (if whole then .refuted else .unknown,none)
  | .unknown => return (.unknown,none)

/-- Only the answer, to find out whether a proof is worth its effort. It declares nothing, and the solver gives it a
small part of its work: an answer that takes long costs more than the attempt that it might save. -/
def answer (statement : Expr) : MetaM Answer := do
  if statement.hasFVar || statement.hasMVar || statement.hasLooseBVars || statement.hasLevelParam then return .unknown
  let some (text,whole) ← ((query statement).run false).run | return .unknown
  match (← send s!"quick {text}").1 with
  | .refuted => return if whole then .refuted else .unknown
  | a => return a

end Hence.Core.Tactic.Solver
