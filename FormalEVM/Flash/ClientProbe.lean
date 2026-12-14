import FormalEVM.Flash.ClientReady

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 540000

variable {k : Token.Scope} {s : DSL.State} {z : Nat} {p q : Process}

def probe := Route.probe

theorem read (p : Process) : Decodes .fees (Pure.input (probe.child p)) := by
  apply (fees_iff _).mpr
  change (0:Nat) = 0 ∧ 4 ≤ probe.input.length ∧ Flash.id .fees = EVM.read 4 probe.input
  decide +kernel

/-- A failed read has no data and no deeper observations. -/
def Denied (p q : Process) : Prop :=
  ∃ r, run (probe.ticket p).entry (probe.child p) = some r ∧
    r.exit.success = false ∧ data r.exit = [] ∧ r.observed = [] ∧
    q.observations = p.observations ++ [⟨.staticCall,probe.child p,r.exit,r.gasLeft⟩]

variable [ClientSite]

structure Probed (k : Token.Scope) (s : DSL.State) (z : Nat) (p q : Process) : Prop where
  path : Path (probe.atCall p) q
  ready : Ready k s z q
  cpu : q.cpu = ⟨52,[],probe.memory⟩
  payload : q.env.data = p.env.data
  journal : q.journal = p.journal.touch 256
  seen : q.journal.depth + 1 ≤ 1024 → Denied p q

theorem Ready.probeReturned (h : Ready k s z p) {r : Outcome} (no : r.exit.success = false) :
    Ready k s z (resume (probe.ticket p) r) := by
  have post := probe.stopped p r no
  refine ⟨?_,?_,h.owner,h.writable,?_,?_,?_⟩
  · rw [image,post]; exact h.program
  · rw [post]; exact h.pool
  · rw [post]; exact h.tally
  · rw [post]; exact h.phase
  · rw [post]; exact h.asset.move rfl rfl

private theorem silent (h : Ready k s z p) :
    ∃ r, run (probe.ticket p).entry (probe.child p) = some r ∧
      r.exit.success = false ∧ data r.exit = [] ∧ r.observed = [] := by
  have active : phaseWord (probe.ticket p).entry (probe.child p) ≠ 0 := by
    rw [h.lock]; exact borrowerNZ
  rcases noRead (by rfl) (h.lender probe) active (read p) with stop|⟨_,_,rev⟩
  · exact ⟨_,stop,rfl,rfl,rfl⟩
  · exact ⟨_,rev,rfl,rfl,rfl⟩

theorem denied (h : Ready k s z p) :
    V1.Abort (probe.atCall p) ∨ ∃ q, Probed k s z p q := by
  rcases probe.startCall p h.program with stop|⟨deep,path⟩|⟨_,entered⟩
  · exact .inl stop
  · let q := probe.refused p
    have ready : Ready k s z q :=
      ⟨h.program,h.pool,h.owner,h.writable,h.tally,h.phase,h.asset.move rfl rfl⟩
    rcases probe.branch q ready.program rfl with stop|after
    · exact .inl (stop.prev path)
    exact .inr ⟨probe.proceed q,path.trans after,ready.advance _ _,rfl,rfl,rfl,
      fun d => False.elim (Nat.not_le_of_gt deep d)⟩
  obtain ⟨r,ran,no,empty,none⟩ := silent h
  let q := resume (probe.ticket p) r
  have path := Path.enter entered ran (metered ran)
  have ready : Ready k s z q := h.probeReturned no
  have cpu := probe.resumed p r
  rw [no] at cpu
  rcases probe.branch q ready.program cpu with stop|after
  · exact .inl (stop.prev path)
  refine .inr ⟨probe.proceed q,path.trans after,ready.advance _ _,rfl,rfl,probe.stopped p r no,
    fun _ => ⟨r,ran,no,empty,none,?_⟩⟩
  change p.observations ++ (⟨.staticCall,probe.child p,r.exit,r.gasLeft⟩ :: r.observed) = _
  rw [none]

end FormalEVM.Flash.Client
