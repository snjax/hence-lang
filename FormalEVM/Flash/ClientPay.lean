import FormalEVM.Flash.ClientReady

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

variable {k : Token.Scope} {s t : DSL.State} {z : Nat} {p q : Process}
  {c : Route} {f : Frame} {j : State}

theorem abortRun (native : precompile f.codeAt = false) (h : V1.Abort (start j f)) :
    ∃ r, run j f = some r ∧ r.pending = j ∧ r.exit.success = false := by
  obtain ⟨e,g,obs,kind,done⟩ := h
  refine ⟨⟨j,e,g,obs⟩,?_,rfl,?_⟩
  · unfold run
    rw [native]
    exact done j
  · rcases kind with ⟨rfl,_⟩|rfl <;> rfl

variable [ClientSite]

/-- The two visits to repay are independent CALLs. Each visit runs the
    lender's bytecode and the token's transferFrom and appends its own
    child observations. The receipt also fixes the precise callback amount. -/
structure Paid (k : Token.Scope) (s t : DSL.State) (z : Nat)
    (c : Route) (p q : Process) : Prop where
  path : Path (c.atCall p) q
  ready : Ready k t z q
  cpu : q.cpu = ⟨c.after,[],c.memory⟩
  payload : q.env.data = p.env.data
  depth : p.journal.depth + 1 ≤ 1024
  argument : arg (Pure.input (c.child p)) 4 = c.amount
  paid : ∃ r a logs, run (c.ticket p).entry (c.child p) = some r ∧
    Repay.Receipt k s (c.ticket p).entry (c.child p) r a t logs ∧
    q.journal = {r.pending with depth := p.journal.depth} ∧
    q.observations = p.observations ++
      (⟨.call 0,c.child p,r.exit,r.gasLeft⟩ :: r.observed)

theorem pay (h : Ready k s z p) (layout : Layout k) (collect : c.pays = true)
    (fits : c.amount < EVM.modulus) :
    V1.Abort (c.atCall p) ∨ ∃ t q, Paid k s t z c p q := by
  rcases c.startCall p h.program with stop|⟨_,path⟩|⟨depth,entered⟩
  · exact .inl stop
  · exact .inl ((c.fail (c.refused p) collect h.program rfl).prev path)
  rcases Repay.checked (by rfl) (h.lender c) rfl (h.allow collect) (h.enable layout c)
    with stop|⟨r,a,t,logs,ran,done⟩
  · obtain ⟨r,ran,_,no⟩ := abortRun (by rfl) stop
    let q := resume (c.ticket p) r
    have path := Path.enter entered ran (metered ran)
    have installed : image q = code := by
      rw [image,show q.journal = _ from c.stopped p r no]
      exact h.program
    have frame := c.resumed p r
    rw [no] at frame
    exact .inl ((c.fail q collect installed frame).prev path)
  let q := resume (c.ticket p) r
  have path := Path.enter entered ran (metered ran)
  have yes : r.exit.success = true := by rw [done.exit]; rfl
  have ready : Ready k t z q := h.returned done
  rcases c.branch q ready.program (by
    rw [collect]; exact (c.resumed p r).trans (by rw [yes])) with stop|after
  · exact .inl (stop.prev path)
  refine .inr ⟨t,c.proceed q,path.trans after,ready.advance _ _,rfl,rfl,depth,
    Route.payArg collect fits p,r,a,logs,ran,done,c.passed p r yes,?_⟩
  change _ ++ (⟨c.kind,c.child p,r.exit,r.gasLeft⟩ :: r.observed) = _
  rw [Route.kind,collect,ite_eq_left rfl]
  rfl

end FormalEVM.Flash.Client
