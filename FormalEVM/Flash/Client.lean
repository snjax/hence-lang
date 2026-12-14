import FormalEVM.Flash.ClientSteps

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 570000

def startProbe (j : State) (f : Frame) := prepare probe (authenticated j f)

structure Trace (k : Token.Scope) (s u : DSL.State) (z : Nat)
    (j : State) (f : Frame) (n b : Nat) (r : Outcome) : Prop where
  children : ∃ p q v t, Probed k s z (startProbe j f) p ∧ Denied (startProbe j f) p ∧
    Paid k s t z (.principal n) (prepare (.principal n) p) q ∧
    Paid k t u z (.premium b) (prepare (.premium b) q) v ∧
    r = ⟨v.journal,.returned (EVM.write 32 1),v.env.gas-13,v.observations⟩
  exit : r.exit = .returned (EVM.write 32 1)
  lender : r.pending.ledger.code 256 = Flash.code
  tally : r.pending.ledger.state.current 256 0 = z
  active : r.pending.ledger.state.transient 256 0 = borrowerId
  asset : Loan.Asset k u r.pending

variable {k : Token.Scope} {s : DSL.State} {z n b : Nat} {f : Frame} {j : State}

/-- The literal borrower first probes a forbidden read, then repays
    principal and fee through distinct nested CALLs. Each of those makes a
    further token CALL. A late failure rolls back the earlier repayment. -/
theorem checked (h : Ready k s z (start j f)) (layout : Layout k)
    (native : precompile f.codeAt = false) (sender : Authorized f)
    (principal : arg (Pure.input f) 4 = n) (premium : arg (Pure.input f) 36 = b) :
    V1.Abort (start j f) ∨ ∃ r u, run j f = some r ∧ Trace k s u z j f n b r := by
  have word : n < EVM.modulus := principal ▸ EVM.read_lt 32 _
  have fits : b < EVM.modulus := premium ▸ EVM.read_lt 32 _
  rcases V1.aborted (beginRead h.program sender) with stop|entry
  · exact .inl stop
  have initial : Ready k s z (startProbe j f) := (h.advance _ _).advance _ _
  rcases denied initial with stop|⟨p,probeDone⟩
  · exact .inl (stop.prev entry)
  have path₁ := entry.trans probeDone.path
  have amount : arg (Pure.input p.env) 4 = n := by
    unfold arg
    rw [show (Pure.input p.env).data = _ from probeDone.payload]
    exact principal
  rcases V1.aborted (first probeDone.ready.program probeDone.cpu amount) with stop|a
  · exact .inl (stop.prev path₁)
  let one := Route.principal n
  have ready₁ : Ready k s z (prepare one p) := probeDone.ready.advance _ _
  rcases pay (c := one) ready₁ layout rfl word with stop|⟨t,q,paid₁⟩
  · exact .inl (stop.prev (path₁.trans a))
  have seen := probeDone.seen paid₁.depth
  have path₂ := (path₁.trans a).trans paid₁.path
  have fee : arg (Pure.input q.env) 36 = b := by
    have data : q.env.data = f.data := paid₁.payload.trans probeDone.payload
    unfold arg
    rw [show (Pure.input q.env).data = _ from data]
    exact premium
  rcases V1.aborted (second (n := n) paid₁.ready paid₁.cpu fee) with stop|d
  · exact .inl (stop.prev path₂)
  let two := Route.premium b
  have ready₂ : Ready k t z (prepare two q) := paid₁.ready.advance _ _
  rcases pay (c := two) ready₂ layout rfl fits with stop|⟨u,v,paid₂⟩
  · exact .inl (stop.prev (path₂.trans d))
  have path₃ := (path₂.trans d).trans paid₂.path
  rcases done (b := b) paid₂.ready paid₂.cpu with stop|endPath
  · exact .inl (stop.prev path₃)
  exact .inr ⟨_,u,run_of_path native path₃ (endPath j),
    ⟨p,q,v,t,probeDone,seen,paid₁,paid₂,rfl⟩,rfl,paid₂.ready.pool,paid₂.ready.tally,
    paid₂.ready.phase,paid₂.ready.asset⟩

end FormalEVM.Flash.Client
