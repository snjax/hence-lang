import FormalEVM.Proof.Account.Proxy.Invoke

namespace FormalEVM.Proof.Account.Proxy
open World World.Calls World.Execution
set_option maxRecDepth 9000
variable {d : Config} {j : State} {f : Frame}
def executeCode (d : Config) (j : State) (f : Frame) (image : Bytes) :=
  EVM.Storage.run image (Pure.input f) (Execution.context j f)
    (grant d j f) (localState j f)

private theorem sameRun (d : Config) (j : State) (f : Frame) (image : Bytes) (t : Call)
    (a1 : t.entry.ledger.code t.child.codeAt = image)
    (a2 : Pure.input t.child = Pure.input f)
    (a3 : Execution.context t.entry t.child = Execution.context j f)
    (a4 : t.child.gas = grant d j f)
    (a5 : project t.entry t.child.owner = localState j f) :
    localRun t.entry t.child = executeCode d j f image := by
  simp only [localRun,executeCode,a1,a2,a3,a4,a5]

private theorem inputFrame (f : Frame) (target : Address) (gas : Nat) :
    Pure.input {f with codeAt := target,gas} = Pure.input f := rfl

private theorem contextFrame (j : State) (f : Frame) (target : Address) (gas : Nat) :
    Execution.context j {f with codeAt := target,gas} = Execution.context j f := rfl

private theorem ownerFrame (f : Frame) (target : Address) (gas : Nat) :
    ({f with codeAt := target,gas} : Frame).owner = f.owner := rfl

theorem childCode {image : Bytes}
    (selected : (ticket d j f).entry.ledger.code (ticket d j f).child.codeAt = image) :
    localRun (ticket d j f).entry (ticket d j f).child = executeCode d j f image := by
  have st : project (ticket d j f).entry f.owner = localState j f := by
    have ledger : (ticket d j f).entry.ledger = (paused d j f).journal.ledger := rfl
    have warm : (ticket d j f).entry.warmSlot = (paused d j f).journal.warmSlot := rfl
    rw [project,ledger,warm]
    exact project_patch j f.owner (localState j f)
  have arg : Pure.input (ticket d j f).child = Pure.input f :=
    inputFrame f (message d j f).target (grant d j f)
  have env : Execution.context (ticket d j f).entry (ticket d j f).child =
      Execution.context j f := by
    refine Eq.trans (contextFrame (ticket d j f).entry f (message d j f).target (grant d j f)) ?_
    rfl
  have amount : (ticket d j f).child.gas = grant d j f := rfl
  have owner : (ticket d j f).child.owner = f.owner :=
    ownerFrame f (message d j f).target (grant d j f)
  have st' : project (ticket d j f).entry (ticket d j f).child.owner = localState j f :=
    (congrArg (project (ticket d j f).entry) owner).trans st
  exact sameRun d j f image (ticket d j f) selected arg env amount st'

inductive Answer (d : Config) : EVM.Result → Prop where
  | exception : Answer d .exception
  | revert {left data} (small : List.length data ≤ d.width) : Answer d (.done true data left)
  | success {left data} (small : List.length data ≤ d.width) : Answer d (.done false data left)

end FormalEVM.Proof.Account.Proxy
