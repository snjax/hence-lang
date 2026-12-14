import FormalEVM.Flash.GrantIsolation

namespace FormalEVM.Flash.Anvil
open World World.Execution
set_option maxRecDepth 20000
set_option maxHeartbeats 720000

/-- The calculated client and the issuer of the test token. Both instances
    stay local to this module so imports do not change unrelated deployments. -/
local instance site : ClientSite := ⟨borrower,by decide,by decide,by decide,by decide⟩

local instance issuer : Demo.Funder :=
  ⟨sender,by decide,by decide,by decide,by decide,distinct,by decide⟩

abbrev script := Demo.script
abbrev supports := Supported

/-- The transfers and four loan calls run in sequence from the very same
    world returned by the constructor, with the recipient from CREATE.
    Each projection of `snapshots` reads the actual slots in that receipt. -/
structure Replay (r : Grant.Installed) (p c a b d e : Outcome) (z t : System) : Prop where
  deployment : Grant.Launch (third sender) lender asset sender r
  initiallyClosed : ∀ f : Frame, f.codeAt = borrower → RolledBack r.world f
  execution : Demo.Scenario r p c a b d e z t
  watched : WatchedSeries (GuardedAt borrower) script r.world [p,c,a,b,d,e] e.pending
  snapshots : Demo.Snapshot c.pending 100 5 31 0 ∧ Demo.Snapshot a.pending 100 5 31 0 ∧
    Demo.Snapshot b.pending 101 4 20 1 ∧ Demo.Snapshot d.pending 102 3 0 2 ∧
    Demo.Snapshot e.pending 102 3 0 2

theorem scenario : ∃ r p c a b d e z t, Replay r p c a b d e z t := by
  obtain ⟨r,launch,closed,watch⟩ := protectedDeployment
  have actual := launch
  rw [address] at actual
  have cert : Grant.Certificate Demo.lender Demo.asset Demo.payer r :=
    Grant.Launch.linked actual distinct
  obtain ⟨p,c,a,b,d,e,z,t,run⟩ := Demo.scenarioFrom cert
  exact ⟨r,p,c,a,b,d,e,z,t,launch,closed,run,watch _ _ _ run.run,run.snapshots⟩

variable {r : Grant.Installed} {p c a b d e : Outcome} {z t : System}

/-- Read the final allowance and balance using the address computed by
    Keccak(RLP(sender, 2)), including the rollback of the fourth request. -/
theorem Replay.final (h : Replay r p c a b d e z t) :
    readToken e.pending (.balance 256) = 102 ∧
    readToken e.pending (.balance (third sender).val) = 3 ∧
    readToken e.pending (.allowance (third sender).val 256) = 0 ∧
    Client.funds e.pending = 2 ∧ e.pending.ledger.state.transient 256 0 = 0 := by
  rw [address]
  have done := h.execution.finalState
  exact ⟨done.lender,done.client,done.allowance,done.fees,done.idle⟩

/-- Arbitrary supported requests starting immediately after both transfers.
    The principal and fees come solely from successful calls in the receipts. -/
theorem history (h : Replay r p c a b d e z t)
    {calls : List Invocation} (ok : ∀ i ∈ calls, supports i.frame) :
    ∃ receipts final, series calls c.pending = some (receipts,final) ∧
      receipts.length = calls.length ∧
      OnChain c.pending final (sumBilled (fun n => n) calls receipts)
        (sumBilled Loan.fee calls receipts) ∧
      WatchedSeries (GuardedAt borrower) calls c.pending receipts final := by
  have linked := h.execution.activation.linked
  obtain ⟨rs,last,ran,count,net⟩ := physicalHistory linked ok
  exact ⟨rs,last,ran,count,net,guardedSeries linked.lender linked.borrower ran⟩

/-- Continuing the concrete replay cannot spend any more allowance.
    This also covers failed calls and the visits inside their reverted frames. -/
theorem future (h : Replay r p c a b d e z t)
    {calls : List Invocation} (ok : ∀ i ∈ calls, supports i.frame) :
    ∃ receipts final, series (script ++ calls) r.world = some ([p,c,a,b,d,e] ++ receipts,final) ∧
      WatchedSeries (GuardedAt borrower) (script ++ calls) r.world ([p,c,a,b,d,e] ++ receipts) final ∧
      OnChain e.pending final 0 0 ∧ sumBilled Loan.fee calls receipts = 0 ∧
      Demo.Snapshot final 102 3 0 2 := by
  obtain ⟨rs,last,ran,_,net,fees⟩ := Demo.future h.execution ok
  have chain := Demo.concat h.execution.run ran
  have launch := h.deployment
  rw [address] at launch
  have done := h.execution.finalState
  refine ⟨rs,last,chain,launch.guarded chain,net,fees,?_⟩
  exact ⟨net.lender.trans done.lender,net.borrower.trans done.client,
    (net.finite (by rw [done.allowance];decide)).trans done.allowance,
    net.tally.trans done.fees,net.idle⟩

end FormalEVM.Flash.Anvil
