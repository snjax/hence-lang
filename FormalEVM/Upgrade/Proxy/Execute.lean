import FormalEVM.Upgrade.Proxy.Child
import FormalEVM.Upgrade.Proxy.Finish

namespace FormalEVM.Upgrade.Proxy
open World World.Calls World.Execution
set_option maxRecDepth 5000

def committed (d : Addresses) (j : State) (f : Frame) (st : EVM.Storage.State) :=
  patch (j.touch (message d j f).target) f.owner st

def seen (d : Addresses) (j : State) (f : Frame) (exit : Exit) (left : Nat) :
    List Observation := [⟨.delegateCall,child d j f,exit,left⟩]

def reserve (d : Addresses) (j : State) (f : Frame) := budget d j f - grant d j f

/-- Child exceptions clear the success bit. The proxy then executes REVERT.
    There is still a parent gas check after a successful DELEGATECALL. -/
def settled (d : Addresses) (j : State) (f : Frame) (st : EVM.Storage.State) :
    EVM.Result → Outcome
  | .done false bs left => accepted j (committed d j f st) bs (reserve d j f + left)
      (seen d j f (.returned bs) left)
  | .done true bs left => denied j (reserve d j f + left) (seen d j f (.reverted bs) left)
  | _ => denied j (reserve d j f) (seen d j f .exception 0)

def expectedCode (d : Addresses) (j : State) (f : Frame) (image : Bytes) : Outcome :=
  if f.gas < prepareFee j f + fee d j f then ⟨j,.exception,0,[]⟩
  else if 1024 ≤ j.depth then denied j (budget d j f) []
  else let out := executeCode d j f image
       settled d j f out.2 out.1

def expected (d : Addresses) (j : State) (f : Frame) (s : DSL.State) :=
  expectedCode d j f (implementation s)

variable {d : Addresses} {j : State} {f : Frame} {creator : Address} {s : DSL.State}

private def finalState (d : Addresses) (j : State) (f : Frame) (st : EVM.Storage.State) :=
  patch (ticket d j f).entry f.owner st

private theorem settledState (d : Addresses) (j : State) (f : Frame)
    (st : EVM.Storage.State) (bs : Bytes) (left : Nat) :
    (resume (ticket d j f) ⟨finalState d j f st,.returned bs,left,[]⟩).journal =
    committed d j f st := by
  change patch (patch (j.touch (message d j f).target) f.owner (localState j f)) f.owner st = _
  rw [patch_patch]
  rfl

private theorem relay {p : Process} {t : Call} {st : EVM.Storage.State} {result : EVM.Result}
    {a : Outcome} {b : Outcome} (j : State)
    (enter : beginCall p = .entered t) (native : precompile t.child.codeAt = false)
    (body : localRun t.entry t.child = (result,st))
    (owner : t.child.owner = f.owner)
    (observed : observe t.entry f.owner (result,st) = some a)
    (done : eval j (resume t a) = some b) : eval j p = some b := by
  rw [← owner] at observed
  exact Path.enterStorage enter native body observed j b done

private theorem ownerFrame (f : Frame) (target : Address) (gas : Nat) :
    ({f with codeAt := target,gas} : Frame).owner = f.owner := rfl

private theorem codeFrame (f : Frame) (gas : Nat) :
    ({f with gas} : Frame).codeAt = f.codeAt := rfl

private theorem relayImage (a : Outcome) (h : j.ledger.code f.codeAt = d.runtime)
    (codeEq : a.pending.ledger.code = j.ledger.code) :
    image (resume (ticket d j f) a) = d.runtime := by
  have same : (resume (ticket d j f) a).env.codeAt = f.codeAt :=
    codeFrame f (reserve d j f + a.gasLeft)
  rw [image,same]
  cases ok : a.exit.success
  · have parent : (resume (ticket d j f) a).journal.ledger.code = j.ledger.code := by
      change (a.finish (paused d j f).journal).ledger.code = _
      rw [Attempt.finish,ite_eq_right (by simp [ok])]
      rfl
    rw [parent,h]
  · have parent : (resume (ticket d j f) a).journal.ledger.code = j.ledger.code := by
      change (a.finish (paused d j f).journal).ledger.code = _
      rw [Attempt.finish,ite_eq_left ok]
      exact codeEq
    rw [parent,h]

private theorem forward (proxy : j.ledger.code f.codeAt = d.runtime)
    (native : precompile (ticket d j f).child.codeAt = false)
    (enter : beginCall (before d j f) = .entered (ticket d j f))
    {st : EVM.Storage.State} {result : EVM.Result}
    (body : localRun (ticket d j f).entry (ticket d j f).child = (result,st))
    (answer : Answer result) :
    eval j (before d j f) = some (settled d j f st result) := by
  have owner : (ticket d j f).child.owner = f.owner :=
    ownerFrame f (message d j f).target (grant d j f)
  cases answer with
  | exception =>
    let a : Outcome := ⟨finalState d j f st,.exception,0,[]⟩
    have loaded := relayImage (j := j) (f := f) a proxy rfl
    refine relay (f := f) j enter native body owner (a := a) rfl ?_
    exact (rejectResult (p := resume (ticket d j f) a) loaded (mem := padded d j f) rfl j)
  | @revert left =>
    let a : Outcome := ⟨finalState d j f st,.reverted [],left,[]⟩
    have loaded := relayImage (j := j) (f := f) a proxy rfl
    refine relay (f := f) j enter native body owner (a := a) rfl ?_
    exact (rejectResult (p := resume (ticket d j f) a) loaded (mem := padded d j f) rfl j)
  | @success left bs small =>
    let a : Outcome := ⟨finalState d j f st,.returned bs,left,[]⟩
    let p := resume (ticket d j f) a
    have loaded := relayImage (j := j) (f := f) a proxy rfl
    refine relay (f := f) j enter native body owner (a := a) rfl ?_
    have tail := acceptResult (p := p) loaded (mem := padded d j f) rfl small j
    have post : p.journal = committed d j f st := settledState _ _ _ _ _ _
    rw [post] at tail
    exact tail

/-- Literal bytecode behavior on all calldata, callers, static modes, depth,
    warming and gas budgets. The selected code is read from the live ledger. -/
theorem runCode {image : Bytes} (proxy : j.ledger.code f.codeAt = d.runtime)
    (nativeProxy : precompile f.codeAt = false)
    (selected : (ticket d j f).entry.ledger.code (ticket d j f).child.codeAt = image)
    (native : precompile (ticket d j f).child.codeAt = false)
    (bounded : Answer (executeCode d j f image).1) :
    Execution.run j f = some (expectedCode d j f image) := by
  have startPath := prepare proxy
  unfold expectedCode
  by_cases low : f.gas < prepareFee j f
  · rw [ite_eq_left (by omega)]
    exact run_of_path nativeProxy (.refl _) (startPath.low low j)
  apply run_of_path nativeProxy (startPath.path (by exact Nat.le_of_not_lt low))
  split
  next short =>
    have fail := delegateStep proxy
    rw [ite_eq_left (by omega)] at fail
    exact halt fail j
  next paid =>
    split
    next deep =>
      have fail := refusal proxy (by omega) deep
      have tail := rejectResult (p := declined d j f) proxy (mem := padded d j f) rfl j
      have cost : (declined d j f).env.gas = budget d j f := by
        change budget d j f - grant d j f + grant d j f = _
        unfold grant; omega
      rw [cost] at tail
      exact fail j _ tail
    next depth =>
      have enter := dispatch proxy
      rw [ite_eq_right (by omega),ite_eq_right depth] at enter
      exact forward proxy native enter (childCode selected) bounded

theorem run (h : Ready d j f creator s) :
    Execution.run j f = some (expected d j f s) :=
  runCode h.loaded h.nativeProxy h.selected.1 h.selected.2 h.bounded

end FormalEVM.Upgrade.Proxy
