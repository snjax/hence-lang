import FormalEVM.DSL.Check
import FormalEVM.DSL.Equations

namespace FormalEVM.DSL

/-- Total over a complete finite support. Enlarging the enumeration by zero terms
    or changing its order cannot change the asserted total. -/
def FieldTotal (s : State) (field : String) (total : Nat) : Prop :=
  ∃ support : List Nat,
    (∀ a, s (.field field a) ≠ 0 → a ∈ support) ∧
    ∀ xs : List Nat, xs.Nodup → support ⊆ xs →
      (xs.map (fun a => s (.field field a))).sum = total

def Invariant.holdsAt (s : State) : Invariant → Prop
  | .sum field total => ∃ n, total.eval {read := s} = some n ∧ FieldTotal s field n
  | .holds p => p.eval {read := s} = some 1
  | .every p => ∀ a : Nat, a < 2^160 → p.eval {read := s, args := [a]} = some 1

def Contract.invariant (c : Contract) (s : State) : Prop :=
  (∀ f ∈ c.addresses, Ty.address.fits (s (.scalar f)) = true) ∧
  ∀ i ∈ c.invariants, i.holdsAt s

inductive Reply where
  | reverted
  | malformed
  | returned (n : Nat)
  deriving Repr, DecidableEq

inductive Failure where
  | empty
  | staticViolation
  | typed (name : String) (args : List Nat)
  deriving Repr, DecidableEq

inductive Effect where
  | log (name : String) (args : List Nat)
  | call (target : Nat) (method : Signature) (args : List Nat) (dependency : Dependency)
      (policy : Policy) (reply : Reply)
  deriving Repr, DecidableEq

inductive Result where
  | success (value : Nat)
  | failure (reason : Failure)
  deriving Repr, DecidableEq

/-- The trace includes attempted effects in the order they were requested.
    Reverting a frame rolls back its logs, including any children. -/
structure Outcome where
  result : Result
  trace : List Effect := []
  deriving Repr, DecidableEq

def Outcome.logs (o : Outcome) : List (String × List Nat) :=
  match o.result with
  | .failure _ => []
  | .success _ => o.trace.filterMap fun
    | .log name args => some (name,args)
    | .call .. => none

structure Plan extends Outcome where
  updates : List Update := []
  deriving Repr, DecidableEq

structure Frame where
  updates : List Update := []
  trace : List Effect := []
  pending : List Reply := []
  responses : List Nat := []
  stopped : Option Failure := none
  deriving Repr, DecidableEq

def Frame.fail (f : Frame) (why : Failure := .empty) : Frame :=
  { f with stopped := some why }

/-- Expressions read only the entry snapshot of the phase. -/
def Change.update (c : Context) (k : Key) : Change → Option Update
  | .unknown => some (.unknown k)
  | .constrain caps p => (caps.mapM (fun e : Expr => e.eval c)).map fun ns => .constrain k ns p
  | .assign e => (e.eval c).map (.assign k)
  | .debit e => (e.eval c).map (.debit k)
  | .credit e => (e.eval c).map (.credit k)

def wireArgs (c : Context) : List Ty → List Expr → Option (List Nat)
  | [], [] => some []
  | t :: ts, e :: es => do return (← e.output t c) :: (← wireArgs c ts es)
  | _, _ => none

def Failure.fromNotice (c : Context) : Option Notice → Failure
  | none => .empty
  | some n => match wireArgs c n.inputs n.args with
    | some args => .typed n.name args
    | none => .empty

/-- No response supplied means an incomplete witness, never permission to revert. -/
def Frame.interact (f : Frame) (c : Context) (i : Interaction) : Option Frame := do
  let some target := i.target.output .address c | return f.fail
  let some args := wireArgs c i.method.inputs i.args | return f.fail
  let r :: rs := f.pending | none
  let entry := Effect.call target i.method args i.dependency i.policy r
  let next := {f with trace := f.trace ++ [entry], pending := rs}
  let .returned n := r | return next.fail
  if i.method.output.fits n then return {next with responses := next.responses ++ [n]}
  else return next.fail

def Frame.apply (f : Frame) (c : Context) : Clause → Option Frame
  | .enterTransient => some (if c.static then f.fail .staticViolation else f)
  | .check e => some (if (e.eval c).isSome then f else f.fail)
  | .require p why => some (match p.eval c with
    | some 1 => f
    | some 0 => f.fail (.fromNotice c why)
    | _ => f.fail)
  | .emit n => some (if c.static then f.fail .staticViolation else
    match wireArgs c n.inputs n.args with
    | some args => {f with trace := f.trace ++ [.log n.name args]}
    | none => f.fail)
  | .call i => f.interact c i
  | .write e change => some (if c.static then f.fail .staticViolation else
    match (e.key c).bind (change.update c) with
    | some u => {f with updates := f.updates ++ [u]}
    | none => f.fail)

def enabled (c : Context) : List Expr → Option Bool
  | [] => some true
  | g :: gs => match g.eval c with
    | some 1 => enabled c gs
    | some 0 => some false
    | _ => none

def Frame.step (entry : Context) (f : Frame) (r : Rule) : Option Frame :=
  if f.stopped.isSome then some f else
  let c := {entry with responses := f.responses}
  match enabled c r.guards with
  | some true => f.apply c r.clause
  | some false => some f
  | none => some f.fail

def Frame.close (f : Frame) (m : Method) (c : Context) : Plan :=
  let result := match f.stopped with
    | some e => Result.failure e
    | none =>
      if underfunded c.read f.updates then .failure .empty
      else match m.outputValue {c with responses := f.responses} with
        | some n => .success n
        | none => .failure .empty
  {result, trace := f.trace, updates := f.updates}

def Signature.accepts (sig : Signature) (args : List Nat) : Bool :=
  sig.inputs.length == args.length && (sig.inputs.zip args).all fun (t,n) => t.fits n

/-- A complete decoded request and the exact sequence of external responses.
    A missing or surplus response rejects the witness. -/
def Method.execute (m : Method) (c : Context) (replies : List Reply := []) : Option Plan := do
  if !m.toSignature.accepts c.args then
    if replies.isEmpty then return {result := .failure .empty}
    else none
  let f ← m.body.foldlM (Frame.step c) {pending := replies}
  if f.pending.isEmpty then return f.close m c
  else none

def Plan.realizes (p : Plan) (contract : Contract) (a b : State) : Prop :=
  match p.result with
  | .failure _ => a = b
  | .success _ => Equations p.updates a b ∧ contract.invariant b

/-- Only explicitly described failures are permitted. A failed invariant,
    inconsistent updates or a missing solution leave a proof obligation. -/
def Contract.admits (contract : Contract) (name : String) (ctx : Context) (replies : List Reply)
    (out : Outcome) (next : State) : Prop :=
  contract.valid = true ∧ Ty.address.fits ctx.sender = true ∧ contract.invariant ctx.read ∧
  match contract.method name with
  | none => replies = [] ∧ out = {result := .failure .empty} ∧ ctx.read = next
  | some m => ∃ p, m.execute ctx replies = some p ∧ out = p.toOutcome ∧
    p.realizes contract ctx.read next

/-- Incoming lock belongs to the current storage owner. It is scoped to
    the dynamic extent of the guarded call. Every entry, including a view,
    callback or unknown method, is rejected while the owner is locked. -/
def Contract.enter (contract : Contract) (locked : Bool) (name : String) (ctx : Context)
    (replies : List Reply) (out : Outcome) (next : State) : Prop :=
  if contract.transient && locked then
    replies = [] ∧ out = {result := .failure .empty} ∧ next = ctx.read
  else contract.admits name ctx replies out next

theorem Contract.enter_free (contract : Contract) (name : String) (ctx : Context)
    (replies : List Reply) (out : Outcome) (next : State) :
    contract.enter false name ctx replies out next ↔
    contract.admits name ctx replies out next := by simp [enter]

theorem Contract.enter_locked {contract : Contract} (guarded : contract.transient = true)
    (name : String) (ctx : Context) (replies : List Reply) (out : Outcome) (next : State) :
    contract.enter true name ctx replies out next ↔
    replies = [] ∧ out = {result := .failure .empty} ∧ next = ctx.read := by simp [enter,guarded]

def Contract.initializer (c : Contract) : Method :=
  {name := "constructor", inputs := [], mutability := .nonpayable, output := .unit,
   body := c.creation}

def Contract.initializes (c : Contract) (creator : Nat) (replies : List Reply)
    (out : Outcome) (next : State) : Prop :=
  c.valid = true ∧ Ty.address.fits creator = true ∧
  ∃ p, c.initializer.execute {sender := creator} replies = some p ∧ out = p.toOutcome ∧
    p.realizes c empty next

theorem Plan.initial_zero {p : Plan} {contract : Contract} {s : State} {k : Key}
    (h : p.realizes contract empty s) (untouched : ∀ u ∈ p.updates, u.target ≠ k) : s k = 0 := by
  unfold realizes at h
  split at h
  · subst s; rfl
  · exact h.1.frame untouched

theorem Contract.default_zero {c : Contract} {s : State} {out : Outcome} {sender : Nat}
    (noInit : c.creation = []) (h : c.initializes sender [] out s) : s = empty := by
  obtain ⟨_,_,p,hp,_,hr⟩ := h
  have equal : c.initializer.execute {sender := sender} [] =
      some {result := .success 0} := by rw [initializer,noInit]; rfl
  rw [equal] at hp
  cases hp
  exact funext fun k => Plan.initial_zero hr (by simp)

end FormalEVM.DSL
