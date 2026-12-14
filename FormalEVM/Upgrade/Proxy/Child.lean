import FormalEVM.Upgrade.Proxy.Invoke

namespace FormalEVM.Upgrade.Proxy
open World World.Calls World.Execution World.Examples.Quota
set_option maxRecDepth 5000

def implementation (s : DSL.State) := if s version = 1 then Upgrade.code else Second.code

structure Ready (d : Addresses) (j : State) (f : Frame) (creator : Address) (s : DSL.State)
    : Prop extends Linked d j f.owner where
  active : f.codeAt = f.owner
  originals : ∀ k, k < EVM.modulus → j.ledger.state.original f.owner k < EVM.modulus
  reach : Reachable creator s
  represents : Represents (project j f.owner) s

variable {d : Addresses} {j : State} {f : Frame} {creator : Address} {s : DSL.State}
  {m : Method}

theorem Ready.env (h : Ready d j f creator s) : (Execution.context j f).Valid :=
  ⟨f.sender.isLt,f.owner.isLt,h.originals⟩

theorem Ready.rep (h : Ready d j f creator s) : Represents (localState j f) s :=
  ⟨h.represents.valid,h.represents.model⟩

theorem Ready.loaded (h : Ready d j f creator s) : j.ledger.code f.codeAt = d.runtime :=
  h.active.symm ▸ h.proxy

theorem Ready.nativeProxy (h : Ready d j f creator s) : precompile f.codeAt = false := by
  rw [h.active]; exact h.native

theorem Ready.range (h : Ready d j f creator s) : s version = 1 ∨ s version = 2 := by
  have bounds := (invariant.mp (history h.reach).1).2.2.2
  omega

theorem Ready.address (h : Ready d j f creator s) :
    (message d j f).target = if s version = 1 then d.first else d.second := by
  have tag : (localState j f).current 0 = s version := h.rep.atCell .tag
  change Fin.ofNat _ (d.word ((localState j f).current 0)) = _
  rw [tag, d.link _ h.range]

theorem Ready.selected (h : Ready d j f creator s) :
    (ticket d j f).entry.ledger.code (ticket d j f).child.codeAt = implementation s ∧
      precompile (ticket d j f).child.codeAt = false := by
  change j.ledger.code (message d j f).target = _ ∧ precompile (message d j f).target = false
  rw [h.address, implementation]
  split
  · exact ⟨h.first,h.native1⟩
  · exact ⟨h.second,h.native2⟩

def executeCode (d : Addresses) (j : State) (f : Frame) (image : Bytes) :=
  EVM.Storage.run image (Pure.input f) (Execution.context j f)
    (grant d j f) (localState j f)

def execute (d : Addresses) (j : State) (f : Frame) (s : DSL.State) :=
  executeCode d j f (implementation s)

private theorem sameRun (d : Addresses) (j : State) (f : Frame) (image : Bytes) (t : Call)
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

theorem Ready.child (h : Ready d j f creator s) :
    localRun (ticket d j f).entry (ticket d j f).child = execute d j f s :=
  childCode h.selected.1

theorem Ready.matches (h : Ready d j f creator s) (hit : Matches m (Pure.input f)) :
    ∃ out t, protocol.admits (method m).name
      (Upgrade.context m (Pure.input f) (Execution.context j f) s) [] out t ∧
      ReceiptFor (implementation s) (Pure.input f) (Execution.context j f)
        (localState j f) s m out t := by
  unfold implementation
  split
  · exact methods h.reach h.rep hit h.env
  next second =>
    exact Second.methods h.reach h.rep (h.range.resolve_left second) hit h.env

theorem Ready.malformed (_h : Ready d j f creator s) (bad : ∀ m, ¬Matches m (Pure.input f)) :
    ∃ cost, execute d j f s =
      if grant d j f < cost then (.exception,localState j f)
      else (.done true [] (grant d j f-cost),localState j f) := by
  unfold execute executeCode implementation
  split
  · obtain ⟨cost,run⟩ := Upgrade.malformed bad (Execution.context j f) (localState j f)
    exact ⟨cost,run _⟩
  · obtain ⟨cost,run⟩ := Second.inactive ⟨bad _,bad _⟩ (Execution.context j f) (localState j f)
    exact ⟨cost,run _⟩

inductive Answer : EVM.Result → Prop where
  | exception : Answer .exception
  | revert {left} : Answer (.done true [] left)
  | success {left data} (small : List.length data ≤ 32) : Answer (.done false data left)

theorem Ready.bounded (h : Ready d j f creator s) : Answer (execute d j f s).1 := by
  by_cases bad : ∀ m, ¬Matches m (Pure.input f)
  · obtain ⟨_,run⟩ := h.malformed bad
    rw [run]
    split <;> constructor
  obtain ⟨m,hit⟩ := Classical.not_forall.mp bad
  obtain ⟨out,t,_,cert⟩ := h.matches (Classical.byContradiction hit)
  unfold execute executeCode
  cases cert with
  | readonly _ run => rw [run]; exact .exception
  | revert run => rw [run]; split <;> constructor
  | commit _ _ _ _ _ run =>
    rw [run]
    split
    · exact .exception
    · apply Answer.success; unfold payload; split <;> simp

end FormalEVM.Upgrade.Proxy
