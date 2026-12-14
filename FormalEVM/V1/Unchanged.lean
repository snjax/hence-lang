import FormalEVM.V1.Kept

namespace FormalEVM.V1.Order
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 190000

variable {o : Order} {p : Process} {a b : Outcome}
variable {ka kb : Token.Scope} {sa sb : DSL.State}

theorem Paid.journalA (h : o.Paid ka kb sa sb p a b) :
    (o.startB p a).journal = {a.pending with depth := p.journal.depth} :=
  (o.first p).committed (o.startA p) h.yesA

theorem Paid.journalB (h : o.Paid ka kb sa sb p a b) :
    (o.finish p a b).journal = {b.pending with depth := p.journal.depth} := by
  have eq := (o.second p).committed (o.startB p a) h.yesB
  rw [h.journalA] at eq
  exact eq

private theorem finishEnv (o : Order) (p : Process) (a b : Outcome) :
    (o.finish p a b).env = {p.env with gas := (o.finish p a b).env.gas} := by
  simp only [finish,startB,startA,spend,Site.after,Site.ok,next,Execution.resume,finishCall,
    Site.ticket,Site.paused]

theorem Paid.unchanged (h : o.Paid ka kb sa sb p a b) (pool : p.env.owner.val = 256) :
    o.Kept p (o.finish p a b) := by
  obtain ⟨ca,ta,oa,ba,otherA⟩ := h.resultA.unchanged
  have after := h.resultB.unchanged
  rw [h.journalA] at after
  obtain ⟨cb,tb,ob,bb,otherB⟩ := after
  have other : ∀ addr, addr ≠ (o.first p).target → addr ≠ (o.second p).target →
      b.pending.ledger.state.current addr = p.journal.ledger.state.current addr ∧
      b.pending.warmSlot addr = p.journal.warmSlot addr := by
    intro addr ha hb
    exact ⟨(otherB addr hb).1.trans (otherA addr ha).1,(otherB addr hb).2.trans (otherA addr ha).2⟩
  obtain ⟨ha,hb⟩ := distinctPool h.good pool
  constructor
  · rw [h.journalB]; exact cb.trans ca
  · exact finishEnv _ _ _ _
  · rw [h.journalB]; exact ob.trans oa
  · rw [h.journalB]
  · rw [h.journalB]; exact bb.trans ba
  · rw [h.journalB]; exact other
  · rw [h.journalB]; exact other p.env.owner ha hb
  · rw [h.journalB]
    have eq : b.pending.ledger.state.transient =
        (writeTransient p.journal p.env.owner 0 1).ledger.state.transient := tb.trans ta
    change b.pending.ledger.state.transient p.env.owner 0 = 1
    rw [eq]
    simp [writeTransient]
  · rw [h.journalB]; exact tb.trans ta
  · rfl
  · change Calls.data b.exit = _
    rw [(h.resultB.success h.yesB).data]; rfl

end FormalEVM.V1.Order
