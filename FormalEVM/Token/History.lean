import FormalEVM.Token.Certified
import FormalEVM.Token.Deployment

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (Reachable deployed)

structure Message where
  input : Input
  env : Storage.Env
  gas : Nat

def Message.Supported (a : Message) (keys : Scope) : Prop :=
  a.env.caller < 2^160 ∧ ∀ m, Decodes m a.input → Covers keys a.input a.env m

def Message.eval (a : Message) (image : Bytes) (st : Storage.State) : Storage.Outcome :=
  Storage.run image a.input a.env a.gas st

/-- Only successful calls advance the logical state. -/
def advance (s next : DSL.State) : Result → DSL.State
  | .done false .. => next
  | _ => s

/-- Change the surrounding transaction context without modifying the
    contract's persistent storage. -/
structure Boundary where
  message : Message
  warm : Nat → Bool
  logs : List Storage.Log := []
  refund : Int := 0

def Boundary.enter (b : Boundary) (st : Storage.State) : Storage.State :=
  { st with warm := b.warm, logs := b.logs, refund := b.refund }

def runHistory (image : Bytes) : List Boundary → Storage.State → List Storage.Outcome
  | [], _ => []
  | b :: bs, st =>
    let r := b.message.eval image (b.enter st)
    r :: runHistory image bs r.2

/-- Each recorded result is linked to exactly the entry state for that call.
    Invalid calldata cannot change the model, even if the frame runs out of gas. -/
inductive Explains (image : Bytes) (keys : Scope) (a : Message)
    (entry : Storage.State) (s : DSL.State) : DSL.State → Prop where
  | rejected (bad : ∀ m, ¬ Decodes m a.input)
      (path : ∃ cost, ∀ gas, Storage.run image a.input a.env gas entry =
        ((Bill.mk cost true []).settle gas,entry)) : Explains image keys a entry s s
  | decoded {m : Method} {out : DSL.Outcome} {next : DSL.State}
      (ok : Decodes m a.input)
      (only : ∀ other, Decodes other a.input → m = other)
      (spec : ∀ o t, Admits m a.input a.env s o t ↔ o = out ∧ t = next)
      (receipt : ReceiptFor image keys (method m).output a.input a.env entry s out next) :
      Explains image keys a entry s (advance s next (a.eval image entry).1)

inductive History (image : Bytes) (keys : Scope) :
    List Boundary → Storage.State → DSL.State → List Storage.Outcome → Prop where
  | nil {st s} (valid : Reachable s) (rep : Represents keys st s) :
      History image keys [] st s []
  | cons {st s next} {b : Boundary} {bs results}
      (step : Explains image keys b.message (b.enter st) s next)
      (supported : (b.message.eval image (b.enter st)).1 ≠ .unsupported)
      (tail : History image keys bs (b.message.eval image (b.enter st)).2 next results) :
      History image keys (b :: bs) st s (b.message.eval image (b.enter st) :: results)

variable {image : Bytes} {keys : Scope} {st : Storage.State} {s : DSL.State}

theorem Explains.preserves {a : Message} {next : DSL.State}
    (h : Explains image keys a st s next) (valid : Reachable s) (rep : Represents keys st s) :
    (a.eval image st).1 ≠ .unsupported ∧ Reachable next ∧
      Represents keys (a.eval image st).2 next := by
  cases h with
  | rejected _ path =>
    obtain ⟨cost,path⟩ := path
    rw [Message.eval,path,Bill.settle]
    split <;> exact ⟨by nofun,valid,rep⟩
  | @decoded m out t _ _ spec receipt =>
    have reachable : Reachable t :=
      .call valid ((spec out t).mpr ⟨rfl,rfl⟩)
    unfold Message.eval
    cases receipt with
    | commit _ _ post _ _ run =>
      rw [run]
      split
      · exact ⟨by nofun,valid,rep⟩
      · exact ⟨by nofun,reachable,post⟩
    | revert _ _ run =>
      rw [run]
      split <;> exact ⟨by nofun,valid,rep⟩
    | readonly _ run =>
      rw [run]
      exact ⟨by nofun,valid,rep⟩

theorem Implements.history (h : Implements image)
    (valid : Reachable s) (rep : Represents keys st s)
    (calls : List Boundary) (scope : ∀ b ∈ calls, b.message.Supported keys) :
    History image keys calls st s (runHistory image calls st) := by
  induction calls generalizing s st with
  | nil => exact .nil valid rep
  | cons b bs ih =>
    have entry : Represents keys (b.enter st) s := rep
    obtain ⟨sender,covers⟩ := scope b (.head _)
    have step : ∃ t, Explains image keys b.message (b.enter st) s t := by
      rcases h keys _ _ _ _ valid sender entry covers with ⟨bad,path⟩|⟨m,ok,only,out,t,spec,receipt⟩
      · exact ⟨_,.rejected bad path⟩
      · exact ⟨_,.decoded ok only spec receipt⟩
    obtain ⟨_,step⟩ := step
    obtain ⟨supported,reach,after⟩ := step.preserves valid entry
    exact .cons step supported (ih reach after (fun x hx => scope x (.tail _ hx)))

/-- From creation transaction to the last message in an arbitrary finite
    history. No representation premise is required between messages. -/
theorem lifetime (sender addr gas : Nat) (access : Deployment.AccessList) (keys : Scope)
    (good : sender ≠ 0) (caller : sender < 2^160)
    (funded : Creation.deployGas sender addr access ≤ gas)
    (mint : Apart keys (.balance sender))
    (calls : List Boundary) (scope : ∀ b ∈ calls, b.message.Supported keys) :
    ∃ post, Deployment.run init sender addr 0 gas access =
      .created code post (Creation.deployGas sender addr access) ∧
      History code keys calls post (deployed sender) (runHistory code calls post) := by
  obtain ⟨creation,_,valid,_,rep⟩ := Creation.ready sender addr gas access keys good caller funded
  exact ⟨_,creation,certified.history valid (rep.mpr mint) calls scope⟩

end FormalEVM.Token
