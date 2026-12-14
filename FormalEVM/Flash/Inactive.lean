import FormalEVM.Flash.ClientSteps
import FormalEVM.Flash.View

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

/- Even an authenticated onFlash request made outside the permitted
   callback context aborts. This part of the proof needs no token ledger. -/
def ActiveOwner (j : State) (f : Frame) :=
  f.readOnly = false ∧ j.ledger.state.transient 256 0 ≠ 0 ∧
    j.ledger.state.transient 256 0 = f.owner.val

private structure Inactive (p : Process) : Prop where
  installed : image p = code
  lender : p.journal.ledger.code 256 = Flash.code
  closed : ¬ ActiveOwner p.journal p.env

variable {p q : Process} {j : State} {f : Frame}

private theorem Inactive.next (h : Inactive p) (g : Nat) (b : EVM.Frame) :
    Inactive (Execution.next p g b p.journal) :=
  ⟨h.installed,h.lender,h.closed⟩

private theorem refusedOutcome (h : Refused j f) :
    ∃ r, run j f = some r ∧ r.exit.success = false ∧ r.pending = j := by
  rcases h with fail|⟨_,_,fail⟩ <;> exact ⟨_,fail,rfl,rfl⟩

private theorem failFirst (h : Inactive p) (n : Nat) :
    V1.Abort ((Route.principal n).atCall p) := by
  let c := Route.principal n
  rcases c.startCall p h.installed with stop|⟨_,path⟩|⟨_,entered⟩
  · exact stop
  · exact (c.fail (c.refused p) rfl h.installed rfl).prev path
  have lender : (c.ticket p).entry.ledger.code (c.child p).codeAt = Flash.code := by
    rw [c.entry]
    exact h.lender
  have no (m : Method) : ¬ Allowed (phaseWord (c.ticket p).entry (c.child p)) (c.child p) m := by
    intro ok
    obtain rfl := unique ok.1 (Route.payWire p (c := c) rfl)
    apply h.closed
    refine ⟨ok.2.2.resolve_left (by decide),?_⟩
    have gate : (c.child p).sender.val = phaseWord (c.ticket p).entry (c.child p) := ok.2.1.2
    rw [c.entry] at gate
    have nz : phaseWord (c.ticket p).entry (c.child p) ≠ 0 := ok.2.1.1
    rw [c.entry] at nz
    exact ⟨nz,gate.symm⟩
  obtain ⟨r,ran,fail,_⟩ := refusedOutcome (rejected (by rfl) lender no)
  have path := Path.enter entered ran (metered ran)
  have cpu := c.resumed p r
  rw [fail] at cpu
  have installed : image (resume (c.ticket p) r) = code := by
    rw [image,c.stopped p r fail]
    exact h.installed
  exact (c.fail _ rfl installed cpu).prev path

private theorem afterProbe (h : Inactive p)
    (cpu : p.cpu = ⟨49,[0],probe.memory⟩) : V1.Abort p := by
  rcases probe.branch p h.installed cpu with stop|path
  · exact stop
  let q := probe.proceed p
  have ctx : Inactive q := h.next _ _
  let n := arg (Pure.input q.env) 4
  rcases V1.aborted (first ctx.installed rfl (n := n) rfl) with stop|head
  · exact stop.prev path
  exact (failFirst (p := prepare (.principal n) q) (ctx.next _ _) n).prev (path.trans head)

private theorem unexpected (installed : image p = code)
    (cpu : p.cpu = ⟨49,[1],probe.memory⟩) : V1.Abort p := by
  let q := next p 13 ⟨118,[],probe.memory⟩ p.journal
  have path : Straight p 13 q := Straight.unchanged (by
    rw [cpu,installed]; exact Block.probeAfter _ _ _ 1 _)
  rcases V1.aborted path with stop|ok
  · exact stop
  exact (Route.revertEmpty (p := q) installed rfl).prev ok

private theorem callProbe (h : Inactive p) :
    ∃ r, run (probe.ticket p).entry (probe.child p) = some r ∧
      r.pending.ledger = (probe.ticket p).entry.ledger := by
  let j := (probe.ticket p).entry
  let f := probe.child p
  have installed : j.ledger.code f.codeAt = Flash.code := by
    unfold j
    rw [probe.entry]
    exact h.lender
  by_cases active : phaseWord j f = 0
  · let z : DSL.State := fun _ => p.journal.ledger.state.current 256 0
    have rep : (project j f.owner).current 0 = View.fees z := by
      unfold j
      rw [probe.entry]
      rfl
    have done := View.runExact (f := f) (by rfl) installed rep ⟨read p,active,.inl rfl⟩
    exact ⟨_,done.1,done.2⟩
  obtain ⟨r,ran,_,same⟩ := refusedOutcome
    (noRead (f := f) (by rfl) installed active (read p))
  exact ⟨r,ran,congrArg (·.ledger) same⟩

private theorem abortProbe (h : Inactive p) :
    V1.Abort (probe.atCall p) := by
  rcases probe.startCall p h.installed with stop|⟨_,path⟩|⟨_,entered⟩
  · exact stop
  · have denied : Inactive (probe.refused p) := ⟨h.installed,h.lender,h.closed⟩
    exact (afterProbe denied rfl).prev path
  obtain ⟨r,ran,same⟩ := callProbe h
  have path := Path.enter entered ran (metered ran)
  let q := resume (probe.ticket p) r
  have cpu := probe.resumed p r
  by_cases success : r.exit.success = true
  · have installed : image q = code := by
      change (resume (probe.ticket p) r).journal.ledger.code p.env.codeAt = _
      rw [probe.passed p r success]
      change r.pending.ledger.code p.env.codeAt = _
      rw [same,probe.entry]
      exact h.installed
    rw [success] at cpu
    exact (unexpected installed cpu).prev path
  have fail := Bool.eq_false_iff.mpr success
  rw [fail] at cpu
  have denied : Inactive q := by
    refine ⟨?_,?_,?_⟩ <;> unfold q
    · rw [image,probe.stopped p r fail]; exact h.installed
    · rw [probe.stopped p r fail]; exact h.lender
    · rw [probe.stopped p r fail]; exact h.closed
  exact (afterProbe denied cpu).prev path

theorem inactiveAt (native : precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (lender : j.ledger.code 256 = Flash.code)
    (closed : ¬ ActiveOwner j f) :
    ∃ r, run j f = some r ∧ r.pending = j ∧ r.exit.success = false := by
  by_cases auth : Authorized f
  · apply abortRun native
    rcases V1.aborted (beginRead (j := j) installed auth) with stop|path
    · exact stop
    apply V1.Abort.prev _ path
    exact abortProbe ⟨installed,lender,closed⟩
  obtain ⟨r,ran,failed,same⟩ := refusedOutcome (blocked native installed auth)
  exact ⟨r,ran,same,failed⟩

theorem inactive (native : precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (lender : j.ledger.code 256 = Flash.code) (owner : f.owner = 20)
    (closed : ¬(f.readOnly = false ∧ j.ledger.state.transient 256 0 = 20)) :
    ∃ r, run j f = some r ∧ r.pending = j ∧ r.exit.success = false :=
  inactiveAt native installed lender (fun h => closed ⟨h.1,h.2.2.trans (congrArg Fin.val owner)⟩)

end FormalEVM.Flash.Client
