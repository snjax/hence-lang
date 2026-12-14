import FormalEVM.V1.Kept
import FormalEVM.V1.Custody

namespace FormalEVM.V1
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

namespace Site
variable {p : Process} {a : Outcome} {k : Token.Scope} {s : DSL.State} {c : Site}

/-- The same effect list describes token execution in the DSL and the wire log. -/
def Admitted (c : Site) (s t : DSL.State) (events : List DSL.Effect) : Prop :=
  DSL.Examples.Token.admits (Token.method c.packet.method).name
    {args := c.packet.args,sender := 256,read := s} [] {result := .success 1,trace := events} t

theorem Result.effect (h : c.Result k s p a) (yes : a.exit.success = true)
    (pool : p.env.owner.val = 256) (rw : p.env.readOnly = false) :
    ∃ t events, c.Admitted s t events ∧ Token.Represents k (project a.pending c.target) t ∧
      Token.Trace (context p.journal (c.child p)) (project p.journal c.target)
        events a.pending.ledger.state.logs := by
  obtain ⟨events,t,unique,_,rep,trace⟩ := (h.success yes).transition
  have spec := (unique ⟨.success 1,events⟩ t).mpr ⟨rfl,rfl⟩
  rw [Token.Admits,h.arguments] at spec
  have caller : (context (c.ticket p).entry (c.child p)).caller = 256 := pool
  have mutable : (context (c.ticket p).entry (c.child p)).static = false := rw
  rw [caller,mutable] at spec
  rw [c.entry] at trace
  exact ⟨t,events,spec,rep,trace⟩

end Site

namespace Order
variable {o : Order} {p : Process} {a b : Outcome}
variable {ka kb : Token.Scope} {sa sb : DSL.State}

/-- The first call appends to the initial log. The second uses its updated
    log and commits into the final journal. Both models hold simultaneously
    against that final storage, not just at separate call boundaries. -/
structure Children (ka kb : Token.Scope) (sa sb ta tb : DSL.State) (o : Order)
    (p : Process) (a b : Outcome) (ea eb : List DSL.Effect) : Prop where
  childA : Child sa (Token.method (o.first p).packet.method).name (o.first p).packet.args ta
  childB : Child sb (Token.method (o.second p).packet.method).name (o.second p).packet.args tb
  repA : Token.Represents ka (project (o.finish p a b).journal (o.first p).target) ta
  repB : Token.Represents kb (project (o.finish p a b).journal (o.second p).target) tb
  admitA : (o.first p).Admitted sa ta ea
  admitB : (o.second p).Admitted sb tb eb
  traceA : Token.Trace (context p.journal ((o.first p).child p))
    (project p.journal (o.first p).target) ea a.pending.ledger.state.logs
  traceB : Token.Trace (context a.pending ((o.second p).child p))
    (project a.pending (o.second p).target) eb (o.finish p a b).journal.ledger.state.logs

theorem Paid.children (h : o.Paid ka kb sa sb p a b) (pool : p.env.owner.val = 256) :
    ∃ ta tb ea eb, o.Children ka kb sa sb ta tb p a b ea eb := by
  obtain ⟨ta,ea,admitA,repA,traceA⟩ := h.resultA.effect h.yesA pool h.mutable
  obtain ⟨tb,eb,admitB,repB,traceB⟩ := h.resultB.effect h.yesB pool h.mutable
  have installedA : (o.startB p a).journal = {a.pending with depth := p.journal.depth} :=
    (o.first p).committed (o.startA p) h.yesA
  have installedB : (o.finish p a b).journal = {b.pending with depth := (o.startB p a).journal.depth} :=
    (o.second p).committed (o.startB p a) h.yesB
  have preserved : (o.finish p a b).journal.ledger.state.current (o.first p).target =
      (o.startB p a).journal.ledger.state.current (o.first p).target :=
    ((h.resultB.noninterference h.yesB).2.2.2.2 _ (Ne.symm (o.distinct p h.good))).1
  rw [installedA] at preserved traceB
  refine ⟨ta,tb,ea,eb,⟨ea,admitA⟩,⟨eb,admitB⟩,?_,?_,admitA,admitB,traceA,?_⟩
  · intro k member
    exact (congrFun preserved k.slot).trans (repA k member)
  · rw [installedB]; exact repB
  · rw [installedB]; exact traceB

end Order
end FormalEVM.V1
