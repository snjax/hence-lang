import FormalEVM.DSL.Service.Core
import FormalEVM.DSL.Ambient

namespace FormalEVM.DSL.Service

/-- An empty-calldata stipend call and a typed ABI call have different
    return conventions, even when the payment is zero. -/
inductive Invocation where
  | send (recipient wei : Nat)
  | abi (target wei : Nat) (method : Signature) (args : List Nat)
      (dependency : Dependency) (policy : Policy)
  deriving Repr, DecidableEq

def Invocation.target : Invocation → Nat
  | .send addr _ | .abi addr .. => addr

def Invocation.amount : Invocation → Nat
  | .send _ n | .abi _ n .. => n

def Invocation.static (outer : Bool) : Invocation → Bool
  | .send .. => outer
  | .abi _ _ m .. => outer || m.mutability != .nonpayable

inductive Answer where
  | abi (reply : Reply)
  | send (success : Bool) (data : List UInt8)
  deriving Repr, DecidableEq

def Answer.reply : Answer → Option Reply
  | .abi v => some v
  | .send .. => none

inductive Effect where
  | log (name : String) (args : List Nat)
  | call (request : Invocation) (answer : Answer)
  deriving Repr, DecidableEq

inductive Return where
  | success (values : List Nat)
  | failure (reason : Failure)
  deriving Repr, DecidableEq

structure Outcome where
  result : Return
  trace : List Effect := []
  deriving Repr, DecidableEq

structure Plan extends Outcome where
  updates : List Update := []
  deriving Repr, DecidableEq

def Plan.realizes (p : Plan) (c : Contract) (s t : State) : Prop :=
  match p.result with
  | .failure _ => s = t
  | .success _ => Equations p.updates s t ∧ c.invariant t

def liftEffect : DSL.Effect → Effect
  | .log name args => .log name args
  | .call target m args dep policy r => .call (.abi target 0 m args dep policy) (.abi r)

def liftOutcome (t : Ty) (o : DSL.Outcome) : Outcome :=
  ⟨match o.result with
    | .success n => .success (if t == .unit then [] else [n])
    | .failure e => .failure e,
   o.trace.map liftEffect⟩

/-- The frame holds only the local update equations and response variables.
    The owner is isolated while its external calls run. No tentative update
    can be read by a callback. -/
structure Execution where
  frame : Frame := {}
  pending : List Answer := []
  trace : List Effect := []

namespace Execution

def fail (f : Execution) (e : Failure := .empty) : Execution :=
  {f with frame := f.frame.fail e}

def invoke (f : Execution) (static : Bool) (i : Invocation) : Option Execution := do
  if static && i.amount != 0 then return f.fail .staticViolation
  let r :: rs := f.pending | none
  let g := {f with pending := rs, trace := f.trace ++ [.call i r]}
  match i,r with
  | .send ..,.send ok _ => return if ok then g else g.fail
  | .abi _ _ sig ..,.abi (.returned n) =>
    if sig.output.fits n then
      return {g with frame := {g.frame with responses := g.frame.responses ++ [n]}}
    else return g.fail
  | .abi ..,.abi _ => return g.fail
  | _,_ => none

private def pay (c : Context) (f : Execution) (target amount : Expr) (guards : List Expr) :
    Option Execution := do
  let some active := enabled c guards | return f.fail
  unless active do return f
  let some address := target.output .address c | return f.fail
  let some wei := amount.output .uint c | return f.fail
  f.invoke c.static (.send address wei)

private def interact (c : Context) (f : Execution) (i : Interaction) (payment : Option Expr) :
    Option Execution := do
  let some target := i.target.output .address c | return f.fail
  let some args := wireArgs c i.method.inputs i.args | return f.fail
  let some amount := (payment.getD (.lit 0)).output .uint c | return f.fail
  f.invoke c.static (.abi target amount i.method args i.dependency i.policy)

def step (entry : Context) (f : Execution) (a : Action) : Option Execution := do
  if f.frame.stopped.isSome then return f
  let c := {entry with responses := f.frame.responses}
  match a with
  | .send target amount guards => pay c f target amount guards
  | .rule ⟨[],.call i⟩ payment => interact c f i payment
  | .rule r _ =>
    let g ← Frame.step entry f.frame r
    return {f with frame := {g with trace := []}, trace := f.trace ++ g.trace.map liftEffect}

def close (entry : Context) (f : Execution) (outputs : List Ty) (values : List Expr) : Option Plan := do
  unless f.pending.isEmpty do none
  let result := match f.frame.stopped with
    | some reason => Return.failure reason
    | none =>
      if underfunded entry.read f.frame.updates then .failure .empty
      else match wireArgs {entry with responses := f.frame.responses} outputs values with
        | some ns => .success ns
        | none => .failure .empty
  return {result,trace := f.trace,updates := f.frame.updates}

end Execution

def Body.run (outputs : List Ty) (entry : Context) (f : Execution) : Body → Option Plan
  | .finish xs values => do
    let g ← xs.foldlM (Execution.step entry) f
    g.close entry outputs values
  | .branch xs test yes no => do
    let g ← xs.foldlM (Execution.step entry) f
    if g.frame.stopped.isSome then return ← g.close entry [] []
    match test.eval {entry with responses := g.frame.responses} with
    | some 1 => yes.run outputs entry g
    | some 0 => no.run outputs entry g
    | _ => g.fail.close entry [] []

def reject (rs : List Answer) : Option Plan :=
  if rs.isEmpty then some {result := .failure .empty} else none

def Entry.execute (e : Entry) (payment : Nat) (c : Context) (rs : List Answer) : Option Plan :=
  let accepts := e.inputs.length == c.args.length && (e.inputs.zip c.args).all fun (t,n) => t.fits n
  if accepts && (payment == 0 || e.payable) then e.body.run e.outputs c {pending := rs}
  else reject rs

/-- The selector layer must distinguish empty input from every kind of
    malformed request. Only the former can reach the receiver. -/
inductive Target where
  | empty
  | named (name : String)
  | invalid
  deriving Repr, DecidableEq

def Program.execute (p : Program) (target : Target) (a : Ambient) (c : Context)
    (rs : List Answer) : Option Plan := do
  let entry := {c with read := a.inject c.read}
  match target with
  | .invalid => reject rs
  | .empty =>
    let some b := p.receive | reject rs
    unless c.args.isEmpty do return ← reject rs
    b.run [] entry {pending := rs}
  | .named name =>
    if let some m := p.base.contract.method name then
      if a.value != 0 then return ← reject rs
      let replies ← rs.mapM Answer.reply
      let plan ← m.execute entry replies
      return ⟨liftOutcome m.output plan.toOutcome,plan.updates⟩
    let some method := p.method name | reject rs
    method.execute a.value entry rs

def Program.admits (p : Program) (target : Target) (a : Ambient) (c : Context)
    (rs : List Answer) (o : Outcome) (t : State) : Prop :=
  p.valid = true ∧ a.Valid ∧ Ambient.Clean c.read ∧ Ambient.Clean t ∧
    Ty.address.fits c.sender = true ∧ p.base.contract.invariant (a.inject c.read) ∧
    ∃ plan, p.execute target a c rs = some plan ∧ o = plan.toOutcome ∧
      plan.realizes p.base.contract (a.inject c.read) (a.inject t)

theorem Program.failure {p : Program} {target : Target} {a : Ambient} {c : Context}
    {rs : List Answer} {o : Outcome} {t : State} {e : Failure}
    (h : p.admits target a c rs o t) (failed : o.result = .failure e) : t = c.read := by
  obtain ⟨_,_,pre,post,_,_,plan,_,rfl,ok⟩ := h
  unfold Plan.realizes at ok
  rw [failed] at ok
  exact ((Ambient.inject_eq pre post).mp ok).symm

end FormalEVM.DSL.Service
