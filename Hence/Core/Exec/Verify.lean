import Hence.Core.Exec.Learn
import Hence.Core.Exec.Always
import Hence.Core.Exec.Crowded
import Hence.Core.Exec.Every
import Hence.Core.Exec.Whole
import Hence.Core.Exec.Hint
import Hence.Core.Exec.Library
import Hence.Core.Tactic.Trust
import Hence.Core.Sound.Moments

/-! Commands of a generated certificate. Everything computed here is only a
proposal: the resulting theorem mentions the approved source, the candidate
bytes and the layout, and nothing else has to be believed. -/
namespace Hence.Core

namespace Exec

private def most (f : Leaf → Nat) : Except String (List Leaf) → Nat
  | .ok ls => ls.foldl (fun n l => max n (f l)) 0
  | .error _ => 0

/-- The gas that covers every path which selects no method. A selector of less than four bytes ends in a zero byte. So
short data cannot select a method whose selector ends in another one, and the way through that method does not count. -/
def idleGas (p : Core.Spec) (runtime : EVM.Bytes) (cuts : List Cut) (fuel : Nat) : Nat :=
  let others := (p.methods.map fun m => EVM.methodID m.canonical).filter (· % 256 ≠ 0)
  let void (l : Leaf) := others.any fun k => l.state.path.contains (.test (isSelector k) true)
  let gas (w : Way) := most (fun l => if void l then 0 else l.state.need)
    (listed ((Code.ofBytes runtime).cutting cuts) fuel (w.route p).start)
  -- With `receive any()` no call is without a method.
  if p.receiver.isSome then 0 else max (gas .brief) (gas .unknown)

/-- The gas of a constructor with the deposit of the code. -/
def startGas (runtime init : EVM.Bytes) (fuel : Nat) : Nat :=
  most (fun l => max l.state.need (l.state.cost + EVM.Deployment.deposit runtime))
    (listed (Code.ofBytes init) fuel (birthRoute init.length).start)

end Exec

end Hence.Core

namespace Hence.Core.Verify
open Lean Meta Elab Command Term

register_option hence.core.effort : Nat := {
  defValue := 1000000
  descr := "heartbeats, in thousands, that one path of the code may take"
}

/-- Only paths whose label contains this text, or one of several that `|` separates, are tried. For debugging: a run
with a filter never ends in a certificate. -/
register_option hence.core.only : String := {defValue := "", descr := "restrict the paths"}

/-- Without it every path proves the starts and rounds of its loops itself. For runs that measure a few paths each. -/
register_option hence.core.shared : Bool := {defValue := true, descr := "prove what a function owes once for all paths"}

/-- The runtime bytes, in hexadecimal digits, of another version of the code with the same hints. Paths that it has as well
are not proved again, only their gas is compared with the claim. The constructor is left out. For tests that change a few
instructions of a long contract: such a run never ends in a certificate either. -/
register_option hence.core.since : String := {defValue := "", descr := "leave out the paths of an earlier version"}

register_option hence.core.jobs : Nat := {
  defValue := 6
  descr := "how many paths of a method are proved at the same time"
}

/-- For controls, which need only one reason to refuse a package. -/
register_option hence.core.first : Bool := {defValue := false, descr := "stop at the first open condition"}

unsafe def evalUnsafe (α : Type) (type value : Expr) : MetaM α := evalExpr α type value

@[implemented_by evalUnsafe]
opaque evalAs (α : Type) (type value : Expr) : MetaM α

/-- Adds a declaration that the kernel has accepted. By default Lean checks
declarations later and turns a rejected theorem into an axiom of the same
statement, which would leave a certificate that proves nothing. -/
private def admit (decl : Declaration) (compile := false) : MetaM Unit := do
  let env ← getEnv
  try
    withOptions (Elab.async.set · false) <| if compile then addAndCompile decl else addDecl decl
  catch e => setEnv env; throw e

/-- Adds a declaration of another thread. Code does not move with it, and the audit runs the statements
about these definitions once more, so they are compiled again. -/
private def adopt (decl : Declaration) : MetaM Unit := do
  if decl matches .defnDecl _ then
    try admit (compile := true) decl catch _ => admit decl
  else admit decl

/-- Adds the declarations of another thread. Two proofs may have asked the solver the same question or
share a part, which is there already then. -/
private def adoptAll (decls : Array Declaration) : MetaM Unit := do
  for d in decls do
    match d with
    | .axiomDecl v => if let some (.axiomInfo w) := (← getEnv).find? v.name then if v.type == w.type then continue
    | .thmDecl v => if let some (.thmInfo w) := (← getEnv).find? v.name then if v.type == w.type then continue
    | _ => pure ()
    adopt d

def theorem_ (name : Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then throwError "the proof of {name} has holes"
  if value.hasSyntheticSorry || value.hasSorry then throwError "open"
  Tactic.Solver.restore value
  -- closing the variables copies every shared term once for each depth it occurs at, and
  -- the kernel would check each copy
  try admit (.thmDecl {name, levelParams := [], type, value := ShareCommon.shareCommon' value})
  catch e =>
    if hence.core.steps.get (← getOptions) then
      let found ← try culprit value catch e => pure (some m!"the search for the step fails: {e.toMessageData}")
      say m!"{name} is refused by the kernel:\n{found.getD "every step alone is accepted"}"
    throw e

def define (name : Name) (type value : Expr) : MetaM Expr := do
  admit (compile := true) (.defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  enableRealizationsForConst name
  return .const name []

/-- `every` for a list of any length: the list is the definition `name` and the proof the theorem `name.all`. No definition has
more than 64 elements, a longer list is joined from pieces. -/
partial def gather (name : Name) (α p : Expr) (xs : Array (Expr × Expr)) : MetaM (Expr × Expr) := do
  let portion := 64
  let (value,proof) ← if xs.size ≤ portion then pure (every α p xs) else do
    let size := (xs.size+portion-1)/portion
    let pieces ← (Array.range ((xs.size+size-1)/size)).mapM fun i =>
      gather (name ++ (`piece).appendIndexAfter i) α p (xs.extract (i*size) ((i+1)*size))
    pure (joined α p pieces)
  let list ← define name (← mkAppM ``List #[α]) value
  let all ← withLocalDeclD `x α fun x => do mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[list,x]) (p.beta #[x]))
  theorem_ (name ++ `all) all proof
  return (list,.const (name ++ `all) [])

def parses (source : String) (p : Core.Spec) : Bool :=
  match Spec.parse source with
  | .ok q => decide (q = p)
  | .error _ => false

theorem parses_ok {source : String} {p : Core.Spec} (h : parses source p = true) :
    Spec.parse source = .ok p := by
  unfold parses at h
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

/-- `core_spec p := source` parses an approved source and states that it did. -/
elab "core_spec " name:ident " := " source:ident : command => do
  let full := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let src ← realizeGlobalConstNoOverloadWithInfo source
    let text ← evalAs String (.const ``String []) (.const src [])
    match Spec.parse text with
    | .error e => throwErrorAt source "the specification does not parse: {e}"
    | .ok p => discard <| define full (.const ``Core.Spec []) (toExpr p)
  let parsed := mkIdent (name.getId ++ `parsed)
  elabCommand (← `(theorem $parsed : Spec.parse $source = .ok $name :=
    Verify.parses_ok (by native_decide)))

def prove (name : Name) (type : Expr) (tac : TSyntax `term) : TermElabM Unit := do
  let value ← withSynthesize <| elabTermEnsuringType tac type
  theorem_ name type value

/-- A theorem rests only on the logic, on results of compiled code and on answers of a solver in this run. -/
def audit (root : Name) (again : Bool := false) : MetaM Unit := do
  let some (.thmInfo _) := (← getEnv).checked.get.find? root | throwError "{root} is not a theorem"
  discard <| Tactic.Trust.grounds root again

/-- Proves a statement by one run of the prover. -/
def solve (name : Name) (type : Expr) (run : MVarId → Tactic.TacticM Unit) : TermElabM Unit := do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  Core.Tactic.Undecided.enter
  let run : TermElabM (List MVarId) := Tactic.run goal.mvarId! do run (← Tactic.getMainGoal); Tactic.setGoals []
  -- what ends a path at its limit of questions has passed all attempts, and here it is an open condition like any other
  let rest ← controlAt CoreM fun back => show CoreM _ from fun c s => do
    try back run c s catch e =>
      if e.isInterrupt && (← (Core.Tactic.Undecided.tired : CoreM Bool) c s) then
        throw (.error .missing m!"the path has asked {← (Core.Tactic.Undecided.hard : CoreM Nat) c s} hard questions, which is its limit")
      throw e
  unless rest.isEmpty do throwError "open"
  theorem_ name type goal

private def kindName (l : Exec.Leaf) : String :=
  match l.owed, l.kind with
  | some (.start ..), _ => "start of the loop"
  | some (.round ..), _ => "round of the loop"
  | some .window, _ => "call"
  | some (.bounds ..), _ => "call of a library"
  | none, .returned => "success"
  | none, .reverted => "revert"
  | none, .fault => "exception"

/-- How deep the terms of a long method may be. -/
private def depth : Nat := 20000

/-- Every path has its own budget, so a long contract needs no larger one. -/
def budget {α : Type} (x : TermElabM α) (part : Nat := 1) : TermElabM α := do
  let max := hence.core.effort.get (← getOptions) * 1000 / part
  let x := withCurrHeartbeats <| withTheReader Core.Context (fun c =>
    {c with maxHeartbeats := max, maxRecDepth := Nat.max c.maxRecDepth depth}) x
  -- an exhausted budget is an open condition like any other
  tryCatchRuntimeEx x fun e =>
    if e.isRuntime then throwError "the search ran out of its budget: {e.toMessageData}" else throw e

/-- A whole certificate has no budget of its own, only its paths have. The list of the paths is a deep term. -/
def unhurried {α : Type} (x : TermElabM α) : TermElabM α :=
  withTheReader Core.Context (fun c => {c with maxHeartbeats := 0, maxRecDepth := Nat.max c.maxRecDepth depth}) x

/-- So many steps a path of the code may take, as in a constructor. The time grows with the square of the steps, so a loop without an end
would otherwise get no answer. The longest path so far, one of ThreePool, takes 2313 steps. -/
def fuel : Nat := Exec.startFuel

/-- Something that the certificate still owes. -/
structure Debt where
  /-- `condition`, `gas`, `layout`, `callee` or `unsupported`. -/
  reason : String
  method : Option String
  path : String
  pc : Nat
  goal : String
  assumptions : List String := []
  /-- Another member of the family, if the problem is not in the contract itself. -/
  contract : Option String := none
  /-- A line of the source, if the place in the code does not tell it. -/
  line : Option Nat := none
  /-- What the condition means for the final state, see `Blame`. -/
  about : List (String × Json) := []
  /-- The path ended at the limit `hence.core.questions`, and that ends the run as well: who sets it does something else then. -/
  tired : Bool := false

def Debt.json (d : Debt) : Json := Json.mkObj <| d.about ++ (d.line.toList.map fun n => ("line",toJson n)) ++ [("contract",(d.contract.map Json.str).getD .null),("reason",d.reason),
  ("method",match d.method with | some m => m | none => Json.null),("path",d.path),("pc",d.pc),
  ("goal",d.goal),("assumptions",Json.arr (d.assumptions.map Json.str).toArray)]

/-- The reason that belongs to a message of the executor. -/
def refusal (e : String) : String :=
  if Exec.mistakes.any (e.endsWith ·) then "condition" else if e.endsWith Exec.tooDear then "gas" else "unsupported"

/-- The code refuses without a reason. -/
private def silent (g : MVarId) : Tactic.TacticM Unit := do
  for g in ← g.applyConst ``And.intro do g.refl

/-- Nobody takes this path. -/
private def idle (leaf : Name) (g : MVarId) : Tactic.TacticM Unit := do
  void leaf (← g.replaceTargetDefEq (← g.getType'))

/-- That the path needs the lock is computed with the rest of the certificate. -/
private def held (g : MVarId) : Tactic.TacticM Unit := do g.assign (.const ``True.intro [])

/-- One certificate in the making. -/
structure Session where
  root : Name
  /-- Where problems are shown. -/
  ref : Syntax
  package : Expr
  spec : Expr
  P : Package
  /-- The heads of the loops with their prices. -/
  cuts : List Exec.Cut
  debts : IO.Ref (Array Debt)
  /-- What the methods of a library may expect of their arguments. -/
  needs : Exec.Needs := []
  /-- What a call of each library gives, and the theorem that it does, see `core_helps`. -/
  helps : List Exec.Help := []
  aided : Option Name := none
  contract : Option String := none
  /-- The functions of the code. -/
  routines : List Exec.Routine := []

/-- What several paths owe inside of one function. -/
private structure Common where
  leaf : Exec.Leaf
  name : Name
  /-- The number of the paths. -/
  uses : Nat
  /-- `name` proves it for any arguments. -/
  proved : Bool
  /-- Without such a proof the first path decides whether the others are tried. -/
  first : IO.Ref (Option (IO.Promise Bool))

/-- The first path that asks gets the promise to keep. The others hear how it went. -/
private def Common.ask (c : Common) : BaseIO (Option (IO.Promise Bool) × Bool) := do
  let mine ← IO.Promise.new
  match ← c.first.modifyGet fun | none => (none,some mine) | some p => (some p,some p) with
  | none => return (some mine,true)
  | some p => return (none,p.result?.get.getD false)

/-- The tables whose entries stand in the code. -/
def Session.graves (s : Session) : List Spec.Table := s.P.spec.tables.filter s.P.oneInCode

/-- The code as the prover follows it, with its lock and its libraries. -/
def Session.code (s : Session) : Exec.Code := s.P.code s.helps

/-- What one path has come to: the declarations of its proof, or what is still owed. -/
private structure Outcome where
  decls : Array Declaration := #[]
  /-- Nobody takes this path, so its results were not compared. -/
  void : Bool := false
  /-- The basis of the proof, if it is not the one that was expected. -/
  basis : Option Expr := none
  debts : List (Debt × MessageData) := []
  /-- What is still owed if no other path has reported it. -/
  same : List (Debt × MessageData) := []
  messages : MessageLog := {}
  traces : PersistentArray TraceElem := {}
  deriving Inhabited

/-- The declarations that a theorem of `env` needs beyond those of `base`, in order. -/
private partial def beyond (base env : Environment) (root : Name) : Except String (Array Declaration) := do
  let rec visit (n : Name) : StateT (NameSet × Array Declaration) (Except String) Unit := do
    if (← get).1.contains n || base.contains n then return
    modify fun (seen,ds) => (seen.insert n,ds)
    let some info := env.checked.get.find? n | throw s!"{n} is unknown"
    for c in info.type.getUsedConstants do visit c
    if let some v := info.value? (allowOpaque := true) then
      for c in v.getUsedConstants do visit c
    let decl ← match info with
      | .thmInfo v => pure (.thmDecl v)
      | .defnInfo v => pure (.defnDecl v)
      | .axiomInfo v => pure (.axiomDecl v)
      | .opaqueInfo v => pure (.opaqueDecl v)
      | _ => throw s!"{n} cannot be moved"
    modify fun (seen,ds) => (seen,ds.push decl)
  return (← (visit root).run ({},#[])).2.2

/-- Runs the jobs on several threads, and `take` on their results in the order of the jobs. Every
job starts from the present environment and leaves it as it is. A result that is `enough` for a run
that stops at the first open condition does not wait for the jobs before it. -/
private def together {α : Type} [Inhabited α] (jobs : Array (TermElabM α)) (enough : α → Bool) (take : Nat → α → TermElabM Unit) :
    TermElabM Unit := do
  let stop ← IO.CancelToken.new
  let (tctx,tst,mctx,mst) := (← readThe Term.Context,← getThe Term.State,← readThe Meta.Context,← getThe Meta.State)
  let run ← jobs.mapM fun job => Core.wrapAsync (cancelTk? := some stop) fun (_ : Unit) => do
    let ((a,_),_) ← ((job.run tctx tst).run mctx mst)
    return a
  let next ← IO.mkRef 0
  let done ← jobs.mapM fun _ => (IO.Promise.new : BaseIO (IO.Promise (Except Exception α)))
  let workers := min jobs.size (max 1 (hence.core.jobs.get (← getOptions)))
  for _ in [0:workers] do
    discard <| (BaseIO.asTask (prio := .dedicated) do
      repeat
        let i ← next.modifyGet fun i => (i,i+1)
        let some act := run[i]? | break
        let some p := done[i]? | break
        p.resolve (← (act ()).toBaseIO) : BaseIO _)
  try
    -- the results that nobody has seen yet, if one of them can end the run
    let mut left := if hence.core.first.get (← getOptions) || 0 < hence.core.questions.get (← getOptions) then done.toList.zipIdx else []
    for i in [0:jobs.size] do
      -- The kernel checks a result when it is taken, which can take long. So each one is taken in its turn while other jobs still run,
      -- and before that comes a look at all that have ended.
      repeat
        let mut rest := []
        for (p,j) in left do
          if ← IO.hasFinished p.result? then
            if let some (.ok a) := p.result?.get then if enough a then take j a
          else rest := (p,j) :: rest
        left := rest.reverse
        if left.all (·.2 != i) then break
        let tasks := left.map (·.1.result?)
        if h : 0 < tasks.length then discard <| IO.waitAny tasks h
      let some r := done[i]?.bind fun p => p.result?.get | throwError "a path was dropped"
      match r with
      | .ok a => take i a
      | .error e => throw e
  finally
    -- after a failure nobody waits for the rest
    stop.set
    next.set jobs.size

/-- Says what is open. -/
def Debt.say (d : Debt) (ref : Syntax) (report : MessageData) : MetaM Unit := do
  logErrorAt ref report
  logInfoAt ref m!"hence-open {d.json.compress}"
  if hence.core.first.get (← getOptions) || d.tired then throwErrorAt ref "stopped at the first open condition"

def Session.owe (s : Session) (d : Debt) (report : MessageData) : MetaM Unit := do
  s.debts.modify (·.push d)
  let d := {d with contract := s.contract}
  -- the messages come out at the end, and a run that takes too much memory may not get there
  say m!"hence-open {d.json.compress}"
  d.say s.ref (← if d.reason == "condition" then Tactic.Solver.noting report else pure report)

/-- The gas of one round of every loop whose hints do not name it. A round is explored with a price
that exceeds everything else. A loop inside of another one is priced first. The hints name the outer one before it, and
its unknown price is above all rounds of the inner one. -/
def priced (p : Core.Spec) (code : Exec.Code) (cuts : List Exec.Cut) (needs : Exec.Needs := []) (known : Exec.Route := []) : List Exec.Cut :=
  let starts := (Exec.ways p).map fun w => Exec.Route.start (w.given needs ++ known ++ w.route p)
  let huge := 2^64
  let above := fun (i : Nat) => 2^(64+320*(cuts.length-1-i))
  let step (cuts : List Exec.Cut) : List Exec.Cut :=
    let rounds := starts.flatMap fun s => match Exec.listed (code.cutting cuts) fuel s with
      | .ok ls => ls.filterMap fun l => match l.owed with
        | some (.round c _ _ spent) => some (c.pc,spent)
        | _ => none
      | .error _ => []
    cuts.map fun c =>
      let most := rounds.foldl (fun m (pc,spent) => if pc = c.pc then max m spent else m) 0
      if huge ≤ c.price && 0 < most && most < huge then {c with price := most} else c
  let out := (List.range (cuts.length+1)).foldl (fun cs _ => if cs.any (huge ≤ ·.price) then step cs else cs)
    (cuts.zipIdx.map fun (c,i) => if c.bound > 0 && c.price = 0 then {c with price := above i} else c)
  -- a loop without a round in these paths
  out.map fun c => if huge ≤ c.price then {c with price := 0} else c

/-- The parts of a specification that conditions mention. -/
private def exposed (name : Name) (spec : Expr) (p : Core.Spec) : MetaM Unit := do
  for (n,proj,lit) in [(`events,Expr.const ``Spec.events [],toExpr p.events),
      (`errors,Expr.const ``Spec.errors [],toExpr p.errors),
      (`tables,Expr.const ``Spec.tables [],toExpr p.tables),
      (`invariants,Expr.const ``Spec.invariants [],toExpr p.invariants),
      (`creation,Expr.const ``Spec.creation [],toExpr p.creation),
      (`decoding,Expr.const ``Spec.decoding [],toExpr p.decoding)] do
    theorem_ (name ++ n) (← mkEq (mkApp proj spec) lit) (← mkEqRefl lit)
    let some ext ← getSimpExtension? `core_flow | throwError "core_flow"
    addSimpTheorem ext (name ++ n) true false .local 1000

/-- A constant for the specification of a callee. -/
private def opened (name : Name) (p : Core.Spec) : MetaM Expr := do
  let e ← define name (.const ``Core.Spec []) (toExpr p)
  exposed name e p
  return e

/-- Where the tables of numbers live: the place, its index among those of its word, and the entry itself. -/
private def _root_.Hence.Core.Package.homes (P : Package) : List (String × Place × Nat × Storage.Entry) :=
  (P.places.filter fun (_,p) => p.part.boundsWord).filterMap fun (t,p) => (P.layout.entries[p.entry]?).map fun e =>
    (t,p,(P.among p.entry p.field).idxOf (t,p),e)

def Session.open_ (name : Name) (ref : Syntax) (package : Name) (loops : List Exec.Cut) (needs : Exec.Needs := [])
    (aided : Option Name := none) : MetaM Session := do
  Tactic.Solver.required
  let E := Expr.const package []
  let P ← evalAs Package (.const ``Package []) E
  let helps ← match aided with
    | some n => evalAs (List Exec.Help) (toTypeExpr (List Exec.Help)) (.const (n ++ `list) [])
    | none => pure []
  let spec ← mkAppM ``Package.spec #[E]
  exposed name spec P.spec
  let limits := toExpr P.limits
  theorem_ (name ++ `limits) (← mkEq (← mkAppM ``Package.limits #[E]) limits) (← mkEqRefl limits)
  let some ext ← getSimpExtension? `core_flow | throwError "core_flow"
  addSimpTheorem ext (name ++ `limits) true false .local 1000
  let cuts := priced P.spec (P.code helps) loops needs P.known
  let k : Known := {
    package := E, spec := P.spec, leaf := .anonymous, low := .anonymous, method := .anonymous, flow := .anonymous
    kind := .reverted, inputs := [], homes := P.homes, graves := P.spec.tables.filter P.oneInCode}
  for (n,type,value) in ← onceForAll k name do theorem_ n type value
  return {root := name, ref, package := E, spec, P, cuts, debts := ← IO.mkRef #[], needs, helps, aided}

/-- The places of the tables, if the contract stores strings or this method receives some. -/
private def Session.texts (s : Session) (inputs : List Spec.Slot) : Option (List (String × Place)) :=
  if s.P.parts.any (·.2 != .whole) || inputs.any (·.wire == .string) then some s.P.places else none

/-- The places of long strings with the number of words behind the hash of each. -/
private def Session.behind (s : Session) : List (String × Place × Nat) :=
  s.P.places.filterMap fun (t,p) => if p.part == .long then some (t,p,s.P.behind p) else none

def Session.settle (s : Session) : MetaM Unit := do
  let n := (← s.debts.get).size
  if n > 0 then throwErrorAt s.ref "{n} open conditions"

/-- Stops if there are too many ways through one of these methods. Otherwise nothing happens, also if something is open, since
a partial check leaves out paths and goes on. -/
private def Session.crowded (s : Session) (ms : List (String × Spec.Method)) : MetaM Unit := do
  let found := ms.filterMap fun (title,m) => m.crowded.map (title,·)
  for (title,line,goal) in found do
    s.owe {reason := "unsupported", method := some title, path := "", pc := 0, goal, line := some line} m!"{title}: {goal}"
  unless found.isEmpty do s.settle

/-- What is known where the code begins. -/
private def Session.start (s : Session) (w : Exec.Way) : Exec.Sym := Exec.Route.start (w.begin s.P s.needs)

/-- The theorem `name : ∀ xs, lhs = …` with the cases of `method` written out. The user knows it as `title`. -/
private def cased (title : String) (name method : Name) (xs : Array Expr) (lhs : Expr) : TermElabM Unit := do
  say s!"cases of {method}"
  let line := s!"{title}, the cases of the specification"
  let start ← IO.monoMsNow
  say line
  try
    let rhs ← mkFreshExprMVar (Expr.const ``Spec.Flow [])
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
    let id := mkIdent (`_root_ ++ method)
    -- a long method is a deep term
    let (left,_) ← withTheReader Core.Context (fun c => {c with maxRecDepth := max c.maxRecDepth depth}) <|
      Elab.runTactic goal.mvarId! (← `(tactic| (core_normal $id:ident; try exact rfl)))
    unless left.isEmpty do throwError "{method}: the specification has no normal form"
    let normal ← instantiateMVars rhs
    theorem_ name (← mkForallFVars xs (← mkEq lhs normal)) (← mkLambdaFVars xs (← instantiateMVars goal))
  finally say s!"{line}\n  over after {(← IO.monoMsNow) - start} ms"

/-- A theorem `flow = …` with the cases of a method written out. `call` gives
the arguments found by a valuation. -/
def Session.cases (s : Session) (title : String) (name : Name) (method : Name) (m : Expr) (first : Bool)
    (call : Expr → Expr) : TermElabM Unit := do
  withLocalDecl `inst .instImplicit (.const ``EVM.Hash []) fun inst =>
  withLocalDeclD `σ (.const ``Exec.Val []) fun σ =>
  withLocalDeclD `s (.const ``Spec.State []) fun st => do
    let c ← mkAppM ``ctx #[← mkAppM ``Exec.Val.base #[σ],← mkAppM ``Exec.Val.frame #[σ]]
    cased title name method #[inst,σ,st] <| mkAppN (.const ``Spec.Method.flow []) #[s.spec,toExpr first,m,st,c,call σ]

/-- The specifications of the certified callees, as far as this contract uses their answers. A
callee that does not offer the method is not certified for it, and nothing is learnt. -/
private def Session.learnt (s : Session) : TermElabM (List Learnt) := do
  let mut out := []
  let mut terms : List (String × Expr) := []
  for ((n,sig),i) in (certified s.P.spec).zipIdx do
    let some p := s.P.peers.lookup n | continue
    let some m := p.methods.find? (·.canonical == sig.canonical) | continue
    unless Learnt.useful sig && Abi.offers p sig do continue
    let term ← match terms.lookup n with
      | some e => pure e
      | none =>
        let e ← opened (s.root ++ `callee ++ Name.mkSimple n) p
        terms := (n,e) :: terms
        pure e
    let method := s.root ++ (`callee_method).appendIndexAfter i
    let flow := s.root ++ (`callee_flow).appendIndexAfter i
    let fact := s.root ++ (`callee_fact).appendIndexAfter i
    let E ← define method (.const ``Spec.Method []) (toExpr m)
    let numbers := (List.range (Spec.flat m.inputs).length).map fun i => (Name.mkSimple s!"a{i}",fun (_ : Array Expr) => pure (Expr.const ``Nat []))
    try
      withLocalDeclD `s (.const ``Spec.State []) fun st =>
      withLocalDeclD `c (.const ``Spec.Ctx []) fun c =>
      withLocalDeclsD numbers.toArray fun as => do
        cased s!"{n}.{sig.canonical}" flow method (#[st,c] ++ as) <| mkAppN (.const ``Spec.Method.flow [])
          #[term,toExpr false,E,st,c,← mkListLit (.const ``Nat []) as.toList]
    catch e =>
      trace[Hence.core] "nothing is learnt from {n}.{sig.name}: {e.toMessageData}"
      continue
    let look ← mkEq (← mkAppM ``List.lookup #[toExpr n,← mkAppM ``Package.peers #[s.package]]) (← mkAppM ``Option.some #[term])
    prove (fact ++ `look) look (← `(by native_decide))
    prove (fact ++ `offers) (← mkEq (mkApp2 (.const ``Abi.offers []) term (toExpr sig)) (.const ``Bool.true [])) (← `(by native_decide))
    let found ← withLocalDeclD `m (.const ``Spec.Method []) fun x => do
      let test ← mkAppM ``BEq.beq #[.app (.const ``Spec.Method.canonical []) x,.app (.const ``Spec.Signature.canonical []) (toExpr sig)]
      mkEq (← mkAppM ``List.find? #[← mkLambdaFVars #[x] test,← mkAppM ``Core.Spec.methods #[term]]) (← mkAppM ``Option.some #[E])
    prove (fact ++ `found) found (← `(by native_decide))
    withLocalDeclD `args (toTypeExpr (List Nat)) fun args =>
    withLocalDeclD `vs (toTypeExpr (List Nat)) fun vs =>
    withLocalDecl `t .implicit (.const ``Nat []) fun t =>
    withLocalDecl `v .implicit (.const ``Nat []) fun v => do
      let call ← mkAppM ``Spec.Request.call #[t,v,toExpr sig,args,← mkAppM ``Spec.Trust.certified #[toExpr n]]
      withLocalDeclD `h (← mkAppM ``Package.says #[s.package,call,← mkAppM ``Spec.Reply.returned #[vs]]) fun h => do
        let e ← mkAppM ``Exec.says_gives #[args,vs,.const (fact ++ `look) [],.const (fact ++ `offers) [],.const (fact ++ `found) [],h]
        let xs := #[args,vs,t,v,h]
        theorem_ fact (← mkForallFVars xs (← inferType e)) (← mkLambdaFVars xs e)
    out := out ++ [{callee := n, signature := sig, spec := p, term, fact, flow}]
  return out

/-- How the option `hence.core.only` names a path. -/
private def pathName (index j : Nat) (label : String) (l : Exec.Leaf) : String :=
  s!"{index}.{j} {label}, {kindName l} at pc {l.state.pc}"

/-- Whether the option `hence.core.only` chooses a path with this name. -/
private def chosenBy (filter name : String) : Bool :=
  (filter.splitOn "|").any fun part => (name.splitOn part).length > 1

/-- Whether the option `hence.core.only` names a method, and not this entry. Then nobody has to know the paths of the entry. -/
def leftOut (filter title : String) : Bool :=
  !filter.isEmpty && (filter.splitOn "|").all fun part => part.startsWith " " && part.endsWith ", " && part != s!" {title}, "

/-- Whether an earlier version has the same path, and nothing else is to be said about it: it does nothing `bad` and keeps to
the `claim`. -/
private def repeated (before : List Exec.Leaf) (bad : Exec.Leaf → Option String) (claim : Nat) (l : Exec.Leaf) : Bool :=
  before.contains l && (bad l).isNone && max l.state.need l.state.cost ≤ claim

/-- A path that is proved in two steps, see `Exec.Basis.fitted`: the names of its two leaves and of their tables. -/
private structure Fitted where
  (owing asked knowing tables : Name)
  (owes knows : Exec.Leaf)
  basis : Expr

/-- The code may read a value back that it has just stored, before the last change of the entry. If the accesses to the storage
make sense once such values fit their bits, this is what the path owes first. -/
private def fits (P : Package) (room : String → Place → Nat) (tag : String → Name) (l : Exec.Leaf) : MetaM (Option Fitted) := do
  let fs := l.loose P room
  if fs.isEmpty then return none
  let (.ok asked,.ok tables) := ((l.owing fs).lower P room,(l.knowing fs).lower P room) | return none
  let name := fun {α : Type} [ToExpr α] (t : String) (type : Name) (x : α) => do discard <| define (tag t) (.const type []) (toExpr x)
  name "owing" ``Exec.Leaf (l.owing fs)
  name "asked" ``Exec.Lowered asked
  name "knowing" ``Exec.Leaf (l.knowing fs)
  name "tables" ``Exec.Lowered tables
  return some {
    owing := tag "owing", asked := tag "asked", knowing := tag "knowing", tables := tag "tables", owes := l.owing fs, knows := l.knowing fs
    basis := mkApp3 (.const ``Exec.Basis.fitted []) (toExpr fs) (.const (tag "asked") []) (.const (tag "tables") [])}

/-- Proves the conditions of the paths of one entry. Returns the paths and the
proof of `∀ y ∈ paths, condition y.1 y.2`. `doors` are the values of the lock at which it is open. `bad` says
what a path does that it must not. -/
def Session.paths (s : Session) (index : Nat) (label : String) (method : Option String)
    (leaves : List Exec.Leaf) (doors : List Nat) (claim : Nat) (extra : Nat)
    (bad : Exec.Leaf → Option String) (condition : Expr → Expr → MetaM Expr)
    (goal : Name → Name → Exec.Leaf → Option (MVarId → Tactic.TacticM Unit))
    (known : Option (Name → Name → Exec.Leaf → Known) := none) (common : Array Common := #[]) (before : List Exec.Leaf := [])
    (fitting := false) (tables : (String → Place → Nat) → Exec.Leaf → Except String Exec.Lowered := fun room l => l.lower s.P room) : TermElabM (Expr × Expr) := do
  let filter := hence.core.only.get (← getOptions)
  let widths := s.P.widths
  let room := s.P.wide widths
  let basis := fun t => mkApp (.const ``Exec.Basis.table []) t
  let excluded := fun t => mkApp (.const ``Exec.Basis.barred []) t
  -- every path with its table, if it has one
  let mut jobs : Array (TermElabM Outcome) := #[]
  let mut found : Array (Expr × Expr × Name) := #[]
  for (l,j) in leaves.zipIdx do
    let at_ := s!"{label}, {kindName l} at pc {l.state.pc}"
    let tag := fun (t : String) => s.root ++ Name.mkSimple s!"{t}_{index}_{j}"
    let leaf ← define (tag "leaf") (.const ``Exec.Leaf []) (toExpr l)
    unless filter.isEmpty || chosenBy filter (pathName index j label l) do
      s.debts.modify (·.push {reason := "condition", method, path := at_, pc := l.state.pc, goal := "skipped"})
      continue
    let mut debts : List (Debt × MessageData) := []
    let debt : Debt := {reason := "condition", method, path := s!"{kindName l} {index}.{j}", pc := l.state.pc, goal := ""}
    if let some goal := bad l then
      debts := ({debt with goal},m!"{at_}: {goal}") :: debts
    let need := max l.state.need (l.state.cost + extra)
    unless need ≤ claim do
      debts := ({debt with reason := "gas", goal := s!"{need} ≤ {claim}"},
        m!"{at_}: needs {need} gas, but {claim} is claimed") :: debts
    if debts.isEmpty && before.contains l then
      s.debts.modify (·.push {reason := "condition", method, path := at_, pc := l.state.pc, goal := "skipped"})
      continue
    let locked := l.held s.P doors
    let mut table : Option Expr := none
    let mut seen : Option Expr := none
    let mut fitted : Option Fitted := none
    unless locked && debts.isEmpty do
      match tables room l with
      | .error e =>
        if debts.isEmpty && fitting then fitted ← fits s.P room tag l
        if debts.isEmpty && known.isSome then
          seen := some (← define (tag "glimpse") (.const ``Exec.Lowered []) (toExpr (l.glimpse s.P room)))
        debts := ({debt with reason := "layout", goal := e},m!"{at_}: {e}") :: debts
      | .ok low => if debts.isEmpty then table := some (← define (tag "tables") (.const ``Exec.Lowered []) (toExpr low))
    found := found.push (leaf,match table,seen with
      | some t, _ => basis t
      | none, some t => excluded t
      | none, none => .const ``Exec.Basis.closed [],tag "path")
    let fit := fitted
    let owed := debts
    let tables := table
    let glimpse := seen
    jobs := jobs.push do
      let name := s!"{index}.{j}/{leaves.length} {at_}"
      say name
      let start ← IO.monoMsNow
      let spent ← work
      let base ← getEnv
      let proof_ : TermElabM (Array Declaration) := do
        match beyond base (← getEnv) (tag "path") with
        | .ok ds => return ds
        | .error e => throwError "the proof cannot be kept: {e}"
      let mut out : Outcome := {debts := owed}
      let mut posed := 0
      if locked && owed.isEmpty then
        budget <| solve (tag "path") (← condition leaf (.const ``Exec.Basis.closed [])) held
        out := {decls := ← proof_}
      else
        let shared := common.findSome? fun c => (l.guess c.leaf).map ((c,·))
        if let (some tables,some (c,words),true) := (tables,shared,shared.any (·.1.proved)) then
          let words ← define (tag "words") (toTypeExpr (List Exec.W)) (toExpr words)
          let general := Expr.const c.name []
          let yes := fun (n : Name) (e : Expr) => do
            prove (tag n.toString) (← mkEq e (.const ``Bool.true [])) (← `(by native_decide))
            return Expr.const (tag n.toString) []
          let fits ← yes `fits (mkAppN (.const ``Exec.Leaf.follows []) #[leaf,.const (c.name ++ `leaf) [],words])
          let loops ← yes `loops (.app (.const ``Exec.Leaf.loops []) leaf)
          let type ← condition leaf (basis tables)
          let args := type.getAppArgs
          let here := mkAppN (.const ``Exec.Leaf.Always.instance []) #[words,leaf,.const (c.name ++ `leaf) [],general,fits]
          theorem_ (tag "path") type (mkAppN (.const ``Exec.Condition.once []) #[args[0]!,args[1]!,leaf,tables,here,loops])
          out := {decls := ← proof_}
        else if let some tables := tables then
          let also := match shared with
            | some (c,_) => s!", which {c.uses} paths owe in a function that they share"
            | none => ""
          let (promise,go) ← match shared with
            | some (c,_) => c.ask
            | none => pure (none,true)
          -- the same search has failed for another path, where it is reported
          unless go do
            say s!"{name}\n  open like another path of the same function"
            return {same := [({debt with goal := "open like another path of the same function"},m!"{at_}: open condition")]}
          try
            let some run := goal (tag "leaf") (tag "tables") l
              | throwError "on this path the code does not refuse a call that selects no method. Whether a call can take it was not examined"
            stage "path" <| budget <| solve (tag "path") (← condition leaf (basis tables)) run
            posed := ← Core.Tactic.Undecided.hard
            out := {decls := ← proof_}
          catch e =>
            let (tired,most) := (← Core.Tactic.Undecided.tired,← Core.Tactic.Undecided.hard)
            setEnv base
            let about := if tired then [("questions",toJson most)] else Blame.about e.toMessageData
            out := {debts := [({debt with goal := ← e.toMessageData.toString, about, tired},
              m!"{at_}: open condition{also}{indentD (← addMessageContextFull e.toMessageData)}")]}
          if let some p := promise then p.resolve out.debts.isEmpty
        if let some fit := fit then
          -- what a `try` assigns is lost in its `catch`
          let first ← IO.mkRef true
          try
            for (name,leaf,low,l) in [("fits",fit.owing,fit.asked,fit.owes),("rest",fit.knowing,fit.tables,fit.knows)] do
              let some run := goal leaf low l | throwError "nothing is known about the values"
              stage name <| budget <| solve (tag name) (← condition (.const leaf []) (basis (.const low []))) run
              first.set false
            let type := fun (leaf low : Name) => condition (.const leaf []) (basis (.const low []))
            theorem_ (tag "path") (← condition leaf fit.basis) (mkApp4 (.const ``And.intro [])
              (← type fit.owing fit.asked) (← type fit.knowing fit.tables) (.const (tag "fits") []) (.const (tag "rest") []))
            out := {decls := ← proof_, basis := some fit.basis}
          catch e =>
            setEnv base
            let part := "what the code stores before its last change fits its bits"
            let first ← first.get
            let goal := (if first then part ++ ": " else "") ++ (← e.toMessageData.toString)
            out := {debts := [({debt with reason := if first then "layout" else "condition", goal, about := Blame.about e.toMessageData},
              m!"{at_}: {if first then part else "open condition"}{indentD (← addMessageContextFull e.toMessageData)}")]}
        -- nothing is owed for a path that no call takes, whatever it does with the lock
        let tired := out.debts.any (·.1.tired)
        if !out.debts.isEmpty && !tired then
          try
            budget (part := 6) <| solve (tag "path") (← condition leaf (.const ``Exec.Basis.void [])) (idle (tag "leaf"))
            out := {decls := ← proof_, void := true}
          catch _ => setEnv base
        -- a path that the invariants exclude can read places that the layout does not know
        if let (false,some tables,some known) := (out.debts.isEmpty || tired,glimpse,known) then
          try
            budget (part := 6) <| solve (tag "path") (← condition leaf (excluded tables)) (barred (known (tag "leaf") (tag "glimpse") l))
            out := {decls := ← proof_}
          catch _ => setEnv base
      let ms := (← IO.monoMsNow) - start
      trace[Hence.core] "{at_}: {ms} ms"
      let asked := if posed = 0 then "" else s!"\n  asked {posed} hard questions"
      say s!"{name}\n  {if out.debts.isEmpty then "proved" else "open"} after {ms} ms, {((← work)-spent)/1000} beats{asked}"
      return {out with messages := ← Core.getMessageLog, traces := ← getTraces}
  let old := (← getTraces).size
  let said := (← Core.getMessageLog).toList.length
  let lists ← IO.mkRef #[]
  let first := hence.core.first.get (← getOptions)
  together jobs (fun out => if first then !out.debts.isEmpty else out.debts.any (·.1.tired)) fun i out => do
    -- a job starts with the messages and traces that were there before
    for m in out.messages.toList.drop said do modifyThe Core.State fun s => {s with messages := s.messages.add m}
    modifyTraces fun ts => (out.traces.toArray.extract old out.traces.size).foldl (·.push ·) ts
    for (d,m) in out.debts do s.owe d m
    if (← s.debts.get).isEmpty then for (d,m) in out.same do s.owe d m
    if out.debts.isEmpty then
      -- the kernel checks each proof again, now in the environment of the certificate
      adoptAll out.decls
      let some (leaf,basis,path) := found[i]? | throwError "a path was dropped"
      let e ← mkAppM ``Prod.mk #[leaf,if out.void then .const ``Exec.Basis.void [] else out.basis.getD basis]
      lists.modify (·.push (e,.const path []))
  let pair ← mkAppM ``Prod #[.const ``Exec.Leaf [],.const ``Exec.Basis []]
  let holds ← withLocalDeclD `y pair fun y => do mkLambdaFVars #[y] (← condition (← mkAppM ``Prod.fst #[y]) (← mkAppM ``Prod.snd #[y]))
  gather (s.root ++ (`paths).appendIndexAfter index) pair holds (← lists.get)

def global (n : Name) : Ident := mkIdent (`_root_ ++ n)

/-- Proves `claim` by computing it. If that fails the package is rejected and not the run. -/
def Session.computed (s : Session) (name : Name) (claim : Expr) (goal : String) : TermElabM Unit := do
  try prove name claim (← `(by native_decide))
  catch e =>
    s.owe {reason := "unsupported", method := none, path := "", pc := 0, goal} m!"{goal}: the check fails{indentD e.toMessageData}"
    s.settle

/-- A contract that calls others or has loops is explored with its lock. Limits are facts about
whole histories, and only these certificates speak about them inside of an entry. The same goes for the ether of the
contract, which others can change between two calls. -/
def Session.calls (s : Session) : Bool :=
  s.P.guard.isSome || s.P.spec.owes.isSome || !s.cuts.isEmpty || !s.P.children.isEmpty || !s.P.limits.isEmpty || !s.P.libraries.isEmpty ||
      (Exec.ways s.P.spec).any fun w =>
    match Exec.listed s.code fuel (s.start w) with
    | .ok ls => ls.any (!·.state.sent.isEmpty)
    | .error _ => false

/-- Why the limits of the package hold. `core_limits` has proved it for the list that the package names. -/
private def Session.limited (s : Session) : MetaM Term := do
  if s.P.limits.isEmpty then return ← `(.inl rfl)
  let some value := (← getConstInfo s.package.constName!).value? | throwErrorAt s.ref "the package has no definition"
  let names := getStructureFields (← getEnv) ``Package
  let some i := names.idxOf? `limits | throwErrorAt s.ref "limits"
  let some list := (value.getArg! i).constName? | throwErrorAt s.ref "the limits of a package are the result of core_limits"
  unless (← getEnv).contains (list ++ `proved) do throwErrorAt s.ref "{list} is not the result of core_limits"
  return ⟨global (list ++ `proved)⟩

private def wayName : Exec.Way → String
  | .brief => "calldata without a selector"
  | .unknown => "unknown selector"
  | .receive _ | .other _ => "receive()"
  | .method m => m.canonical

/-- The share of its budget for a condition that is tried once for all callers. Whether an invariant holds at the start of a
loop often depends on facts that only the callers know, and they prove it with these facts if the search fails here. A round
follows from the invariant, so it gets the whole budget. So does a start if the function has `told` what it takes for granted:
the callers know no more then, and each of them would try in vain. -/
private def Exec.Leaf.share (l : Exec.Leaf) (told : Bool) : Nat := if !told && l.owed matches some (.start ..) then 4 else 1

/-- Proves for any arguments what a function owes, if more than one path comes there. With the option
`hence.core.only` it is proved for the chosen paths, and with `hence.core.since` for those that `before` has not. -/
private def Session.common (s : Session) (code : Exec.Code) (ways : List (Exec.Way × Nat))
    (walked : Array (Except String (List Exec.Leaf))) (before : Array (List Exec.Leaf)) : TermElabM (Array Common) := do
  unless hence.core.shared.get (← getOptions) do return #[]
  let some back := code.dead | return #[]
  let all := walked.toList.flatMap fun | .ok ls => ls.filter (·.loops) | .error _ => []
  let owed := s.routines.map fun r => (r.told code,r.owes code back fuel)
  let own := (owed.flatMap (·.2)).eraseDups
  let counted := own.map fun g => (g,(all.filter fun l => (l.guess g).isSome).length)
  let filter := hence.core.only.get (← getOptions)
  let whole := filter.isEmpty && before.isEmpty
  let chosen := if whole then all else ways.flatMap fun (w,i) => match walked[i]? with
    | some (.ok ls) => (ls.zipIdx.filter fun (l,j) => l.loops && !(before.getD i []).contains l &&
        (filter.isEmpty || chosenBy filter (pathName i j (wayName w) l))).map (·.1)
    | _ => []
  let used := (counted.filter fun (g,n) => 1 < n && (whole || chosen.any fun l => (l.guess g).isSome)).toArray
  let jobs ← used.zipIdx.mapM fun ((g,n),i) => do
    let name := s.root ++ Name.mkSimple s!"shared_{i}"
    let leaf ← define (name ++ `leaf) (.const ``Exec.Leaf []) (toExpr g)
    return (do
      let label := s!"{kindName g} at pc {g.state.pc}, for {n} paths"
      say label
      let start ← IO.monoMsNow
      let spent ← work
      let base ← getEnv
      let out : Outcome ← try
          budget (part := Exec.Leaf.share g (owed.any fun (told,ls) => told && ls.contains g)) <| solve name (.app (.const ``Exec.Leaf.Always []) leaf) <| always {
            package := s.package, spec := s.P.spec, facts := s.root, leaf := name ++ `leaf, low := .anonymous, method := .anonymous
            flow := .anonymous, kind := g.kind, inputs := []}
          match beyond base (← getEnv) name with
          | .ok ds => pure {decls := ds}
          | .error e => throwError "the proof cannot be kept: {e}"
        catch e =>
          setEnv base
          say m!"{label}: {e.toMessageData}"
          pure {void := true}
      say s!"{label}\n  {if out.void then "open" else "proved"} after {(← IO.monoMsNow) - start} ms, {((← work)-spent)/1000} beats"
      return out : TermElabM Outcome)
  let lists ← IO.mkRef #[]
  together jobs (fun _ => false) fun i out => do
    adoptAll out.decls
    let some (leaf,uses) := used[i]? | throwError "a condition was dropped"
    let name := s.root ++ Name.mkSimple s!"shared_{i}"
    lists.modify (·.push {leaf, name, uses, proved := !out.void, first := ← IO.mkRef none})
  lists.get

/-- The line that creates a contract. -/
private def creates (child : String) : Spec.Body → Option Nat
  | .stop | .ret _ => none
  | .step line _ s rest => (match s with
    | .create name .. => if name == child then some line else none
    | _ => none) <|> creates child rest
  | .branch _ _ yes no rest => creates child yes <|> creates child no <|> creates child rest
  | .inline _ _ _ _ body rest => creates child body <|> creates child rest

/-- Proves `P.Runtime`, or `P.Checked` if the contract calls others. `closed` asks for `P.Runtime` as well, as
`name.closed`, from the same paths. -/
def Session.runtime (s : Session) (name : Name) (calls : Bool) (closed := false) : TermElabM Unit := do
  let ways := (Exec.ways s.P.spec).zipIdx
  if s.aided.isNone && !s.P.libraries.isEmpty then
    for L in s.P.libraries do
      let goal := s!"the library at {L.address} is verified with the contract that asks it"
      s.owe {reason := "callee", method := none, path := "", pc := L.calls.headD 0, goal}
        m!"{s.P.spec.name} asks a library whose certificate is missing"
    s.settle
  -- Before anything else, since short calldata can also run into such a method.
  s.crowded <| ways.filterMap fun (w,_) => match w with
    | .method m | .receive m => some (wayName w,m)
    | _ => none
  unless decide s.P.layout.named.Nodup do
    s.owe {reason := "layout", method := none, path := "", pc := 0, goal := "every named input of the storage is named once"}
      m!"the layout names an input twice"
  unless s.P.layout.risk.clean do
    s.owe {reason := "layout", method := none, path := "", pc := 0, goal := "the keccak of each named input lies apart from the others and from the fixed slots"}
      m!"under keccak, a named input of the layout meets another one or a fixed slot"
  for l in s.P.limits do
    unless s.P.houses l do
      s.owe {reason := "layout", method := none, path := "", pc := 0, goal := s!"every value of {l.table} has a place in the storage"}
        m!"the layout has no place for some keys of {l.table}"
  let code := if calls then s.code.cutting s.cuts else s.P.text
  let bad := fun (doors : List Nat) (l : Exec.Leaf) =>
    if calls then
      if l.minds s.P doors then none
      else match l.owed with
        | some .window => some "the lock is not tested before a call that leaves methods open"
        | some (.bounds ..) => some "the lock is not tested before a call of a library"
        | some _ => some "the lock is not tested before a loop"
        | none => some "every path that passes the lock finds it open and leaves it as it was"
    else if l.plain && l.state.sent.isEmpty then none
    else some "the path makes no call and writes no transient storage"
  let mut parts : Array Expr := .replicate ways.length default
  let mut proofs : Array (Expr × Expr) := .replicate ways.length default
  let known ← s.learnt
  let only := hence.core.only.get (← getOptions)
  let walked : Array (Except String (List Exec.Leaf)) := (ways.map fun (w,_) =>
    if leftOut only (wayName w) then .ok [] else Exec.listed code fuel (s.start w)).toArray
  -- Too many paths of one method are known before the others are proved, which can take long. Otherwise nothing happens here, also
  -- if something is open, since a partial check leaves out paths and goes on.
  let mut full := false
  for (w,i) in ways.drop 2 ++ ways.take 2 do
    if let some (.error e) := walked[i]? then
      if e = Exec.crowding then
        let method := match w with | .method _ | .receive _ | .other _ => some (wayName w) | _ => none
        s.owe {reason := refusal e, method, path := "", pc := 0, goal := e} m!"{wayName w}: the code cannot be followed, {e}"
        full := true
  if full then s.settle
  let since := hence.core.since.get (← getOptions)
  let before ← if since.isEmpty then pure #[] else do
    unless hexOk since do throwError "hence.core.since is no hexadecimal number"
    let old := Core.hex since
    let old := if calls then {s.P with runtime := old}.code.cutting s.cuts else {s.P with runtime := old}.text
    pure (ways.map fun (w,_) => match Exec.listed old fuel (s.start w) with | .ok ls => ls | .error _ => []).toArray
  let common ← s.common code ways walked before
  -- Methods first. Other calldata can run into a faulty method, which should be named.
  for (w,i) in ways.drop 2 ++ ways.take 2 do
    if leftOut only (wayName w) then
      s.debts.modify (·.push {reason := "condition", method := some (wayName w), path := "", pc := 0, goal := "skipped"})
      continue
    let method := s.root ++ (`method).appendIndexAfter i
    let flow := s.root ++ (`flow).appendIndexAfter i
    let ((label,sig,way) : String × Option String × Expr) ← match w with
      | .brief => pure (wayName w,none,.const ``Exec.Way.brief [])
      | .unknown => pure (wayName w,none,.const ``Exec.Way.unknown [])
      | .method m | .receive m | .other m => do
        let title := wayName w
        let head := match w with
          | .receive _ => ``Exec.Way.receive
          | .other _ => ``Exec.Way.other
          | _ => ``Exec.Way.method
        -- a method without a chosen path needs no normal form, nor does one that an earlier version has as well
        let filter := hence.core.only.get (← getOptions)
        unless filter.isEmpty && before.isEmpty do
          if let some (.ok leaves) := walked[i]? then
            unless leaves.zipIdx.any fun (l,j) => (filter.isEmpty || chosenBy filter (pathName i j title l)) &&
                !repeated (before.getD i []) (bad (w.doors s.P)) (w.claim s.P) l do
              s.debts.modify (·.push {reason := "condition", method := some title, path := "", pc := 0, goal := "skipped"})
              continue
        let E ← define method (.const ``Spec.Method []) (toExpr m)
        try s.cases title flow method E false fun σ => mkApp3 (.const ``Exec.called []) s.package E σ
        catch e =>
          s.owe {reason := "condition", method := some title, path := "", pc := 0, goal := "the normal form of the specification"}
            m!"{title}: no normal form of the specification{indentD e.toMessageData}"
          continue
        pure (title,some title,mkApp (.const head []) E)
    match walked[i]?.getD (.error "the way is unknown") with
    | .error e =>
      s.owe {reason := refusal e, method := sig, path := "", pc := 0, goal := e} m!"{label}: the code cannot be followed, {e}"
    | .ok leaves =>
      let (part,proof) ← s.paths i label sig leaves (w.doors s.P) (w.claim s.P) 0 (bad (w.doors s.P))
        (fun leaf low => return mkAppN (.const ``Exec.Condition []) #[s.package,way,leaf,low])
        fun leaf low l => match l.owed, w with
          | some .window, .method m | some .window, .receive m | some .window, .other m => some <| path {
              package := s.package, spec := s.P.spec, facts := s.root, clock := s.P.clock, leaf := leaf, low := low, method := method
              flow := flow, kind := l.kind, inputs := m.inputs, words := s.P.lone, graves := s.graves, computed := s.P.recipes
              guard := if w.doors s.P = [0] then s.P.guard else none, offers := true, epoch := l.state.epoch
              texts := s.texts m.inputs, behind := s.behind, parts := s.P.parts}
          | some g, _ => some <| arrival (bounds := g matches .bounds ..) {
              package := s.package, spec := s.P.spec, facts := s.root, clock := s.P.clock, leaf := leaf, low := low, method := method
              flow := flow, kind := l.kind, words := s.P.lone, graves := s.graves, computed := s.P.recipes, limits := if w.doors s.P = [0] then s.P.limits else []
              inputs := match w with | .method m | .receive m | .other m => m.inputs | _ => []}
          | none, .method m | none, .receive m | none, .other m =>
            let k : Known := {
              package := s.package, spec := s.P.spec, facts := s.root, clock := s.P.clock, leaf := leaf, low := low, method := method
              flow := flow, kind := l.kind, inputs := m.inputs, words := s.P.lone, graves := s.graves, computed := s.P.recipes
              guard := if w.doors s.P = [0] then s.P.guard else none, epoch := l.state.epoch, quits := l.quits s.P
              limits := if w.doors s.P = [0] then s.P.limits else []
              texts := s.texts m.inputs, behind := s.behind, parts := s.P.parts}
            some <| path {k with learn := learn known k}
          | none, _ => if l.kind == .reverted && l.data.isEmpty then some silent else none
        (match w with
          | .method m | .receive m | .other m => some fun leaf low l => {
              package := s.package, spec := s.P.spec, facts := s.root, leaf := leaf, low := low, method := method
              flow := flow, kind := l.kind, inputs := m.inputs, words := s.P.lone, graves := s.graves, computed := s.P.recipes}
          | _ => none) common (before.getD i []) (fitting := true)
      parts := parts.set! i part
      proofs := proofs.set! i (← mkAppM ``Prod.mk #[way,part],proof)
  s.settle
  let table ← define (name ++ `parts) (← mkAppM ``List #[.const ``Exec.Part []])
    (← mkListLit (.const ``Exec.Part []) parts.toList)
  if calls then
    for (child,code) in s.P.children do
      unless Exec.isolated (Exec.Code.ofBytes code) Exec.startFuel (Exec.initRoute code.length).start do
        let maker := s.P.spec.methods.findSome? fun m => (creates child m.body).map ((m.canonical,·))
        s.owe {reason := "unsupported", method := maker.map (·.1), path := "", pc := 0, line := maker.map (·.2)
               goal := s!"the constructor of {child} reads the block time or makes a call, which a contract that another one creates cannot do yet, or it takes more than {Exec.startFuel} steps"}
          m!"the constructor of {child} uses an instruction that is not modelled under CREATE, or takes more than {Exec.startFuel} steps"
    s.settle
  let checked ← if calls then do
      let cuts ← define (name ++ `loops) (← mkAppM ``List #[.const ``Exec.Cut []]) (toExpr s.cuts)
      let needs ← define (name ++ `needs) (.const ``Exec.Needs []) (toExpr s.needs)
      let helps ← define (name ++ `helps) (toTypeExpr (List Exec.Help)) (toExpr s.helps)
      mkAppM ``Package.checkCalls #[s.package,needs,helps,cuts,mkNatLit fuel,table]
    else mkAppM ``Package.check #[s.package,mkNatLit fuel,table]
  s.computed (name ++ `checked) (← mkEq checked (.const ``Bool.true [])) "the paths of the code fit together"
  let entry ← mkAppM ``Prod #[.const ``Exec.Way [],.const ``Exec.Part []]
  let holds ← withLocalDeclD `x entry fun x => do
    withLocalDeclD `y (← mkAppM ``Prod #[.const ``Exec.Leaf [],.const ``Exec.Basis []]) fun y => do
      let here := mkAppN (.const ``Exec.Condition []) #[s.package,← mkAppM ``Prod.fst #[x],← mkAppM ``Prod.fst #[y],← mkAppM ``Prod.snd #[y]]
      mkLambdaFVars #[x] <| ← mkForallFVars #[y] <| ← mkArrow (← mkAppM ``Membership.mem #[← mkAppM ``Prod.snd #[x],y]) here
  let (list,all) := every entry holds proofs
  let zipped ← mkAppM ``List.zip #[← mkAppM ``Exec.ways #[← mkAppM ``Package.spec #[s.package]],table]
  let all ← everyOf entry holds zipped list all
  theorem_ (name ++ `paths) (← inferType all) all
  let paths := global (name ++ `paths)
  if calls then
    let limited ← s.limited
    let aided ← match s.aided with
      | some n => pure ⟨global n⟩
      | none => `($(global ``Package.Aided.none) (by rfl))
    prove name (mkApp3 (.const ``Package.CheckedFor []) s.package (.const (name ++ `needs) []) (.const (name ++ `helps) []))
      (← `($(global ``Package.checkCalls_sound) $(global (name ++ `checked)) $limited $aided $paths))
    if closed then
      prove (name ++ `closed_checked) (← mkEq (← mkAppM ``Package.check #[s.package,mkNatLit fuel,table]) (.const ``Bool.true []))
        (← `(by native_decide))
      prove (name ++ `closed) (mkApp (.const ``Package.Runtime []) s.package)
        (← `($(global ``Package.check_sound) $(global (name ++ `closed_checked)) $paths))
  else
    prove name (mkApp (.const ``Package.Runtime []) s.package)
      (← `($(global ``Package.check_sound) $(global (name ++ `checked)) $paths))

/-- Proves `P.Built init need`. -/
def Session.creation (s : Session) (name init : Name) (code : EVM.Bytes) (need : Nat) :
    TermElabM Unit := do
  if leftOut (hence.core.only.get (← getOptions)) "constructor" then
    s.debts.modify (·.push {reason := "condition", method := "constructor", path := "", pc := 0, goal := "skipped"})
    return
  s.crowded [("constructor",s.P.spec.creation)]
  let method := s.root ++ `constructor
  let flow := s.root ++ `constructor_flow
  discard <| define method (.const ``Spec.Method []) (toExpr s.P.spec.creation)
  s.cases "constructor" flow method (.app (.const ``Spec.creation []) s.spec) true fun σ => mkApp3 (.const ``Exec.supplied []) s.package (mkNatLit code.length) σ
  match Exec.listed (Exec.Code.ofBytes code) Exec.startFuel (Exec.birthRoute code.length).start with
  | .error e =>
    s.owe {reason := refusal e, method := "constructor", path := "", pc := 0, goal := e} m!"constructor: the code cannot be followed, {e}"
    s.settle
  | .ok leaves =>
    let deposit := EVM.Deployment.deposit s.P.runtime
    let (part,proof) ← s.paths 1000 "constructor" (some "constructor") leaves [0] need deposit
      (fun l => if l.plain && l.owed.isNone && l.state.sent.isEmpty then none else some "the path makes no call and writes no transient storage")
      (fun leaf low => return mkAppN (.const ``Exec.Founding []) #[s.package,mkNatLit code.length,leaf,low])
      (fun leaf low l => some fun g => do
        if l.kind == .returned && !l.carries s.P code then
          throwError "on this path the constructor does not return the runtime. Whether a deployment can take it was not examined"
        if l.kind == .returned && !l.agrees s.P then
          throwError "on this path the constructor returns code in which one field has different values, or part of a word"
        founding {
          package := s.package, spec := s.P.spec, facts := s.root, clock := s.P.clock, leaf := leaf, low := low, method := method
          flow := flow, kind := l.kind, inputs := s.P.spec.creation.inputs, first := true, computed := s.P.recipes
          start := code.length, texts := s.texts s.P.spec.creation.inputs, behind := s.behind, parts := s.P.parts} g)
      (before := if (hence.core.since.get (← getOptions)).isEmpty then [] else leaves) (tables := fun room l => l.laid s.P room)
    s.settle
    let part ← define (name ++ `part) (.const ``Exec.Part []) part
    theorem_ (name ++ `paths) (← inferType proof) proof
    s.computed (name ++ `checked) (← mkEq (← mkAppM ``Package.checkInit #[s.package,.const init [],
      mkNatLit code.length,mkNatLit need,mkNatLit Exec.startFuel,part]) (.const ``Bool.true [])) "the paths of the constructor fit together"
    prove name (← mkAppM ``Package.Built #[s.package,.const init [],mkNatLit need])
      (← `(Package.checkInit_sound $(global (name ++ `checked)) $(global (name ++ `paths))))

/-- The method speaks of the block time and of a field that remembers a moment. Otherwise it is of no use there that no
such moment is in the future. -/
private def recalls (stamps : List String) (m : Spec.Method) : Bool :=
  let text := toExpr m
  (text.find? (·.isConstOf ``Spec.Ambient.time)).isSome && (text.find? fun e =>
    e.isAppOfArity ``Spec.Expr.read 2 && match e.getArg! 0 with | .lit (.strVal t) => stamps.contains t | _ => false).isSome

/-- Proves which of the listed reasons cannot occur. A reason that resists or takes too long is not
decided and stays in the list, so nothing is owed here. The reasons are independent of each other. A second theorem,
`name.onTime`, excludes those as well that need a remembered moment later than the block. It is missing if there are none. -/
def Session.explain (s : Session) (name : Name) : TermElabM Unit := do
  let homes := s.P.homes
  let revert := Expr.const ``Spec.Revert []
  -- the methods come after the two ways without one, which are those of `receive any()`
  let method := fun (first : Bool) (i : Nat) => s.root ++ if first then `constructor else
    (`method).appendIndexAfter (if s.P.spec.receiver.isSome && i > s.P.spec.methods.length then 0 else i+1)
  let known := fun (first : Bool) (m : Spec.Method) (i : Nat) => ({
    package := s.package, spec := s.P.spec, clock := s.P.clock, facts := s.root, leaf := .anonymous, low := .anonymous
    method := method first i, flow := .anonymous, kind := .reverted, inputs := m.inputs
    first := first, homes := homes, graves := s.graves
    limits := if (Exec.Way.method m).doors s.P = [0] then s.P.limits else []} : Known)
  let cases := fun (i : Nat) => name ++ Name.mkSimple s!"cases_{i}"
  let written := fun (i : Nat) => name ++ Name.mkSimple s!"written_{i}"
  -- The cases of a method are the same for all of its reasons.
  let first := s.P.entries.toArray.zipIdx.map fun ((first,m),i) => show TermElabM Outcome from do
    unless (m.reverts s.P.spec).any fun r => r.cause.inner do return {void := true}
    let base ← getEnv
    let start ← IO.monoMsNow
    try
      budget do
        let (X,proof) ← casesOf (known first m i)
        let X ← define (cases i) (← inferType X) X
        let E := if first then .app (.const ``Spec.creation []) s.spec else .const (method first i) []
        theorem_ (written i) (← mkAppM ``Package.Cases #[s.package,toExpr first,E,mkNatLit (Spec.flat m.inputs).length,X]) proof
      let decls ← match beyond base (← getEnv) (written i) with
        | .ok ds => pure ds
        | .error e => throwError "the cases cannot be kept: {e}"
      say s!"{m.canonical}, the cases of all reasons\n  written after {(← IO.monoMsNow) - start} ms"
      return {decls}
    catch e =>
      setEnv base
      say m!"{m.canonical}, the cases of all reasons\n  each reason writes its own, after {(← IO.monoMsNow) - start} ms{indentD e.toMessageData}"
      return {void := true}
  together first (fun _ => false) fun _ out => adoptAll out.decls
  let stamps := s.P.spec.stamps
  let mut jobs : Array (TermElabM Outcome) := #[]
  let mut places : Array (Nat × Nat) := #[]
  for ((first,m),i) in s.P.entries.zipIdx do
    let E := if first then .app (.const ``Spec.creation []) s.spec else .const (method first i) []
    let once := if (← getEnv).contains (written i) then some (written i) else none
    for (r,j) in (m.reverts s.P.spec).zipIdx do
      unless r.cause.inner do continue
      places := places.push (i,j)
      jobs := jobs.push do
        let never_ := name ++ Name.mkSimple s!"never_{i}_{j}"
        let onTime := never_.str "onTime"
        let row := name ++ Name.mkSimple s!"row_{i}_{j}"
        let label := s!"{m.canonical}, whether the {r.cause.kind} in line {r.line} can fail"
        say label
        let base ← getEnv
        -- the constructor starts from empty tables, and a method that ignores these fields or the block learns nothing
        let helps ← IO.mkRef (!first && recalls stamps m)
        let attempt := fun (late : Bool) => show TermElabM (Option Outcome) from do
          let start ← IO.monoMsNow
          let (goal,sure,says) := if late then (onTime,``Package.NeverOnTime,"only if a remembered moment is later than the block")
            else (never_,``Package.Never,"never")
          try
            let R ← define row revert (toExpr r)
            budget (part := 8) <| solve goal (← mkAppM sure #[s.package,toExpr first,E,R]) <|
              never (known first m i) row once late (if !late && (← helps.get) then some helps else none)
            let decls ← match beyond base (← getEnv) goal with
              | .ok ds => pure ds
              | .error e => throwError "the proof cannot be kept: {e}"
            say s!"{label}\n  {says}, after {(← IO.monoMsNow) - start} ms"
            return some {decls}
          catch e =>
            setEnv base
            say m!"{label}\n  not decided{if late then " with moments in order" else ""}, after {(← IO.monoMsNow) - start} ms{indentD e.toMessageData}"
            return none
        if let some out ← attempt false then return out
        if ← helps.get then if let some out ← attempt true then return out
        return {void := true}
  let excluded ← IO.mkRef (#[] : Array (Nat × Nat × Bool))
  together jobs (fun _ => false) fun i out => do
    if out.void then return
    adoptAll out.decls
    if let some (i,j) := places[i]? then
      excluded.modify (·.push (i,j,(← getEnv).contains ((name ++ Name.mkSimple s!"never_{i}_{j}").str "onTime")))
  -- the list of all excluded rows, first without and then with the assumption about moments
  let conclude := fun (name' : Name) (late : Bool) (says : Name) (by_ : Ident) => show TermElabM Unit from do
    let mut skips : List (List Nat) := []
    let sure := if late then ``Package.NeverOnTime else ``Package.Never
    let method_ ← mkAppM ``Prod #[.const ``Bool [],.const ``Spec.Method []]
    let lists ← mkAppM ``List #[revert]
    let mut lits : Array Expr := #[]
    let mut proofs : Array (Expr × Expr) := #[]
    for ((first,_),i) in s.P.entries.zipIdx do
      let mine := (← excluded.get).filterMap fun (k,j,only) => if k = i && (late || !only) then some (j,only) else none
      skips := skips ++ [(mine.map (·.1)).toList]
      let E := if first then .app (.const ``Spec.creation []) s.spec else .const (method first i) []
      let holds ← withLocalDeclD `r revert fun r => do mkLambdaFVars #[r] (← mkAppM sure #[s.package,toExpr first,E,r])
      let (rows,all) := every revert holds <| ← mine.mapM fun (j,only) => do
        let known := name ++ Name.mkSimple s!"never_{i}_{j}"
        let proof ← if only then pure (.const (known.str "onTime") []) else
          if late then mkAppM ``Package.Never.onTime #[.const known []] else pure (.const known [])
        return (.const (name ++ Name.mkSimple s!"row_{i}_{j}") [],proof)
      lits := lits.push rows
      proofs := proofs.push (← mkAppM ``Prod.mk #[← mkAppM ``Prod.mk #[toExpr first,E],rows],all)
    let rows ← define (name' ++ `rows) (← mkAppM ``List #[lists]) (← mkListLit lists lits.toList)
    prove (name' ++ `checked) (← mkEq (← mkAppM ``Package.rows #[s.package,toExpr skips,rows])
      (.const ``Bool.true [])) (← `(by native_decide))
    let entry ← mkAppM ``Prod #[method_,lists]
    let holds ← withLocalDeclD `x entry fun x => withLocalDeclD `r revert fun r => do
      let of ← mkAppM ``Prod.fst #[x]
      let here ← mkAppM sure #[s.package,← mkAppM ``Prod.fst #[of],← mkAppM ``Prod.snd #[of],r]
      mkLambdaFVars #[x] <| ← mkForallFVars #[r] <| ← mkArrow (← mkAppM ``Membership.mem #[← mkAppM ``Prod.snd #[x],r]) here
    let (list,all) := every entry holds proofs
    let zipped ← mkAppM ``List.zip #[← mkAppM ``Package.entries #[s.package],rows]
    let all ← everyOf entry holds zipped list all
    theorem_ (name' ++ `never) (← inferType all) all
    prove name' (← mkAppM says #[s.package,toExpr skips]) (← `($by_ $(global (name' ++ `checked)) $(global (name' ++ `never))))
  conclude name false ``Package.Reasons (mkIdent ``Package.reasons)
  if (← excluded.get).any (·.2.2) then conclude (name ++ `onTime) true ``Package.OnTime (mkIdent ``Package.on_time)

syntax loopsFrom := " loops " ident
/-- The result of `core_helps`. -/
syntax helpsFrom := " using " ident

/-- The text of a hint file. -/
private def textOf (text : Ident) : MetaM String := do
  evalAs String (.const ``String []) (.const (← realizeGlobalConstNoOverloadWithInfo text) [])

/-- The loops of the code, read from the text of a hint file. A cut that no jump can reach would leave
its loop to be followed round by round, which does not end. What a function takes for granted stands right behind its
entry: no word changes there and no round begins. -/
def loopsOf (code : EVM.Bytes) (x : Option (TSyntax ``loopsFrom)) : MetaM (List Exec.Cut) := do
  let some x := x | return []
  let `(loopsFrom| loops $text:ident) := x | throwUnsupportedSyntax
  match Exec.Hint.cuts (← textOf text) with
  | .ok cs =>
    let target (pc : Nat) := (code[pc]?).any (·.toNat = 0x5b)
    let granted (c : Exec.Cut) := c.bound = 0 && c.vars.isEmpty && c.split.isNone && c.pc != 0 && target (c.pc-1)
    if let some c := cs.find? fun c => !target c.pc && !granted c then
      throwErrorAt x "the loop annotations cannot be read: there is no jump destination at pc {c.pc}"
    return cs
  | .error e => throwErrorAt x "the loop annotations cannot be read: {e}"

def helpsOf (x : Option (TSyntax ``helpsFrom)) : MetaM (Option Name) := do
  let some x := x | return none
  let `(helpsFrom| using $name:ident) := x | throwUnsupportedSyntax
  return some (← realizeGlobalConstNoOverloadWithInfo name)

/-- The functions of the code, read from the same text. -/
private def Session.calling (s : Session) (x : Option (TSyntax ``loopsFrom)) : MetaM Session := do
  let some x := x | return s
  let `(loopsFrom| loops $text:ident) := x | throwUnsupportedSyntax
  match Exec.Hint.routines (← textOf text) with
  | .ok rs => return {s with routines := rs}
  | .error e => throwErrorAt x "the functions cannot be read: {e}"

private def session (root : Name) (ref pkg : Ident) (hints : Option (TSyntax ``loopsFrom)) (helps : Option (TSyntax ``helpsFrom) := none)
    (needs : Exec.Needs := []) : MetaM Session := do
  let package ← realizeGlobalConstNoOverloadWithInfo pkg
  let P ← evalAs Package (.const ``Package []) (.const package [])
  (← Session.open_ root ref package (← loopsOf P.runtime hints) needs (← helpsOf helps)).calling hints

/-- `core_runtime c for p` proves `c : p.Runtime`, or `c : p.CheckedFor [] c.helps` if the
contract calls others. Every path that stays open is
reported with its method, program counter and assumptions. -/
elab "core_runtime " name:ident " for " pkg:ident hints:(loopsFrom)? helps:(helpsFrom)? : command =>
  liftTermElabM <| unhurried do
  let root := (← getCurrNamespace) ++ name.getId
  let s ← session root name pkg hints helps
  s.runtime root s.calls
  audit root

/-- `core_library c for p from init requires text` proves `c : p.CheckedFor c.needs`, `c.computes` and `c.built`, which
says that the creation code `init` installs these bytes. `text` names a hint file that says which arguments the methods
may expect. -/
elab "core_library " name:ident " for " pkg:ident " from " init:ident " requires " text:ident hints:(loopsFrom)? : command =>
  liftTermElabM <| unhurried do
  let root := (← getCurrNamespace) ++ name.getId
  let hint ← evalAs String (.const ``String []) (.const (← realizeGlobalConstNoOverloadWithInfo text) [])
  let needs ← match Exec.Hint.needs hint with
    | .ok ns => pure ns
    | .error e => throwErrorAt text "the bounds of the arguments cannot be read: {e}"
  let s ← session root name pkg hints (needs := needs)
  let s := {s with contract := some s.P.spec.name}
  unless s.P.computes do
    s.owe {reason := "unsupported", method := none, path := "", pc := 0, goal := "a library has no state and calls nobody"}
      m!"{s.P.spec.name} has a state or an instruction that calls, so it is no library"
  s.settle
  prove (root ++ `computes) (← mkEq (← mkAppM ``Package.computes #[s.package]) (.const ``Bool.true [])) (← `(by native_decide))
  let init ← realizeGlobalConstNoOverloadWithInfo init
  let code ← evalAs EVM.Bytes (.const ``EVM.Bytes []) (.const init [])
  let need := Exec.startGas s.P.runtime code Exec.startFuel
  discard <| define (root ++ `need) (.const ``Nat []) (mkNatLit need)
  s.creation (root ++ `built) init code need
  s.runtime root true
  audit root

/-- What its certified callees need, as far as the contract itself shows it. This comes before the
long proofs. -/
private def Session.demands (s : Session) : TermElabM Unit := do
  let name := s.P.spec.name
  for (n,sig) in certified s.P.spec do
    if let some p := s.P.peers.lookup n then
      unless p.methods.any (·.canonical == sig.canonical) do
        s.owe {reason := "callee", method := none, path := "", pc := 0, goal := s!"{n} has the method {sig.canonical}, which {name} calls"}
          m!"{name} calls {sig.canonical} of {n}, which has no such method"
  unless Child.confined ⟨name,s.P,[],0⟩ do
    s.owe {reason := "unsupported", method := none, path := "", pc := 0, goal := s!"{name} creates no contracts, since it relies on certified callees"}
      m!"{name} relies on certified callees, but its bytes contain CREATE, DELEGATECALL or an instruction that is not modelled"
  s.settle

/-- What the bytes of one contract prove by themselves. `alone` says that its constructor makes no
calls. -/
private def Session.parts (s : Session) (init : Name) (code : EVM.Bytes) (need : Nat) (closed := false) : TermElabM Unit :=
    -- the limit of questions is for the contract that can still get another layout, and not for the others of its family
    withOptions (fun o => if s.contract.isSome then hence.core.questions.set o 0 else o) do
  let root := s.root
  s.demands
  unless decide (s.P.Affordable code need) do
    s.owe {reason := "gas", method := none, path := "", pc := 0, goal := "the claims fit a transaction"}
      m!"a claimed gas bound does not fit the limit of {s.P.block}"
  -- both halves report before one of them stops
  try s.creation (root ++ `built) init code need catch e =>
    -- a constructor that is left out is no reason to stop
    let all := (hence.core.only.get (← getOptions)).isEmpty && (hence.core.since.get (← getOptions)).isEmpty
    if (hence.core.first.get (← getOptions) || (← s.debts.get).any (·.tired)) && all then throw e else logException e
  s.runtime (root ++ `runtime) true closed
  s.settle
  prove (root ++ `affordable) (← mkAppM ``Package.Affordable #[s.package,.const init [],mkNatLit need])
    (← `(by native_decide))
  s.computed (root ++ `wire) (← mkEq (← mkAppM ``Abi.static #[s.spec]) (.const ``Bool.true [])) "every argument and result has a form that the encoding knows"
  let steps := mkAppN (.const ``Exec.alone []) #[← mkAppM ``Exec.Code.ofBytes #[.const init []],mkNatLit Exec.startFuel,← mkAppM ``Exec.Route.start #[← mkAppM ``Exec.birthRoute #[← mkAppM ``List.length #[.const init []]]]]
  s.computed (root ++ `alone) (← mkEq steps (.const ``Bool.true [])) "the constructor calls nobody"

/-- The parts as one fact about a member of a family. -/
private def Session.holds (s : Session) (init : Name) (need : Nat) : TermElabM Unit := do
  let root := s.root
  prove (root ++ `code) (← mkEq (← mkAppM ``List.isEmpty #[← mkAppM ``Package.runtime #[s.package]]) (.const ``Bool.false []))
    (← `(by native_decide))
  let part := fun n => Expr.const (root ++ n) []
  let checked := mkApp3 (.const ``Package.CheckedFor.checked []) s.package (part (`runtime ++ `helps)) (part `runtime)
  let child ← mkAppM ``Child.mk #[← mkAppM ``Core.Spec.name #[← mkAppM ``Package.spec #[s.package]],s.package,.const init [],mkNatLit need]
  theorem_ (root ++ `holds) (.app (.const ``Child.Holds []) child) <| mkAppN (.const ``Child.Holds.of [])
    #[child.appFn!.appFn!.appFn!.appArg!,s.package,.const init [],mkNatLit need,mkNatLit Exec.startFuel,
      checked,part `built,part `alone,part `affordable,part `wire,part `code]

/-- What a contract proves for every family that it belongs to. The source binds its specification. -/
structure Member (source : String) (C : Child) : Prop where
  source : Spec.parse source = .ok C.package.spec
  holds : C.Holds

/-- `core_member m for p from init within need` proves what a family needs to know about one of its
contracts. The result is a fact about `m.child`. -/
elab "core_member " name:ident " for " pkg:ident " from " init:ident " within " need:num hints:(loopsFrom)?
    helps:(helpsFrom)? : command =>
  liftTermElabM <| unhurried do
    let root := (← getCurrNamespace) ++ name.getId
    let s ← session root name pkg hints helps
    let s := {s with contract := some s.P.spec.name}
    let init ← realizeGlobalConstNoOverloadWithInfo init
    let code ← evalAs EVM.Bytes (.const ``EVM.Bytes []) (.const init [])
    discard <| define (root ++ `child) (.const ``Child []) (← mkAppM ``Child.mk
      #[← mkAppM ``Core.Spec.name #[← mkAppM ``Package.spec #[s.package]],s.package,.const init [],mkNatLit need.getNat])
    s.parts init code need.getNat
    s.holds init need.getNat
    audit (root ++ `holds)

syntax membersWith := " with " ident+

/-- The steps of `core_certificate`. `closed` asks for `P.Runtime` as well, see `Session.runtime`. -/
def Session.certify (s : Session) (init : Name) (code : EVM.Bytes) (need : Nat) (members : Array Name)
    (closed := false) : TermElabM Unit := do
  let root := s.root
  s.parts init code need closed
  s.explain (root ++ `reasons)
  s.holds init need
  let pair ← mkAppM ``Prod #[.const ``String [],.const ``Child []]
  let rows ← members.mapM fun m => do
    let some info := (← getEnv).find? m | throwError "{m} is missing"
    let (``Member,#[source,child]) := info.type.getAppFnArgs | throwError "{m} is not about a member of a family"
    mkAppM ``Prod.mk #[source,child]
  let others ← define (root ++ `others) (← mkAppM ``List #[pair]) (← mkListLit pair rows.toList)
  let family ← mkAppM ``HAppend.hAppend #[← mkAppM ``Package.alone #[s.package,.const init [],mkNatLit need],
    ← mkAppM ``List.map #[← mkAppOptM ``Prod.snd #[some (.const ``String []),some (.const ``Child [])],others]]
  let all ← evalAs (List Child) (.app (.const ``List [0]) (.const ``Child [])) family
  for C in all do
    for (n,code) in C.package.children do
      unless all.any fun D => D.name = n ∧ D.init = code do
        s.owe {reason := "callee", method := none, path := "", pc := 0, goal := s!"{C.name} creates {n}, so its package is needed"}
          m!"{C.name} creates {n}, whose certificate is missing"
    unless C.backed all do
      s.owe {reason := "callee", method := none, path := "", pc := 0, goal := s!"the certified callees of {C.name} are verified with it"}
        m!"{C.name} relies on a contract whose certificate is missing"
    unless decide (C.package.Endowed C.init C.need all) do
      s.owe {reason := "gas", method := none, path := "", pc := 0, goal := s!"{C.name} can pay for the contracts that it creates"}
        m!"the gas for the contracts that {C.name} creates does not fit the limit of {C.package.block}"
  unless (Open.risk all).clean do
    s.owe {reason := "layout", method := none, path := "", pc := 0, goal := "the keccak of each named input of the family lies apart from the others and from the fixed slots"}
      m!"under keccak, a named input of one member meets one of another member or a fixed slot"
  s.settle
  s.computed (root ++ `related) (← mkEq (.app (.const ``Child.related []) family) (.const ``Bool.true [])) "the packages fit together"
  let each ← members.foldrM (init := ← `(fun _ h => nomatch h)) fun m rest => `(List.forall_mem_cons.mpr ⟨($(global m)).holds,$rest⟩)
  prove (root ++ `certified) (← mkAppM ``Open.Certificate #[family])
    (← `(Child.with_others $(global (root ++ `holds)) $each $(global (root ++ `related))))
  prove root (← mkAppM ``Open.Guarantee #[family]) (← `(Child.family $(global (root ++ `certified))))

/-- `core_certificate c for p from init within need` proves the final guarantee about all histories in
which foreign code runs before, between and during the calls of the contract. A contract without calls
needs it as well: foreign code may use instructions that the model of the EVM lacks, and only
`Open.Guarantee` leaves it abstract. `using h` names what `core_helps` proves about its libraries, and `with a b` the other contracts of the family, each proved by
`core_member`. -/
elab "core_certificate " name:ident " for " pkg:ident " from " init:ident " within " need:num hints:(loopsFrom)?
    helps:(helpsFrom)? others:(membersWith)? : command =>
  liftTermElabM <| unhurried do
    let root := (← getCurrNamespace) ++ name.getId
    let s ← session root name pkg hints helps
    let init ← realizeGlobalConstNoOverloadWithInfo init
    let code ← evalAs EVM.Bytes (.const ``EVM.Bytes []) (.const init [])
    let need := need.getNat
    let members ← match others with
      | none => pure #[]
      | some x => match x with
        | `(membersWith| with $xs*) => xs.mapM fun x => realizeGlobalConstNoOverloadWithInfo x
        | _ => throwUnsupportedSyntax
    s.certify init code need members
    audit root

/-- `core_audit c` fails when `c` rests on anything that was not proved. -/
elab "core_audit " name:ident : command =>
  liftTermElabM <| unhurried do
  audit (← realizeGlobalConstNoOverloadWithInfo name)

end Hence.Core.Verify
