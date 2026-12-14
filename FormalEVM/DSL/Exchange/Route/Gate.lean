import FormalEVM.DSL.Exchange.Route.Reserve

namespace FormalEVM.DSL.Exchange.Full.Route
open Liquidity
open Service (Answer)
open Trade (Eval)

variable {a : Ambient} {s : State} {rs : List Answer} {tr : Trace}
    {caller peer : Nat} {d : Order} {static : Bool} {vs : List Nat} {target : Expr}

private theorem skipTest {p : Prop} [Decidable p] {next : Option Service.Plan} :
    (if p then done rs tr [] else next) = if ¬p then next else done rs tr [] := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 1200000 in
theorem gated (h : Ready a s caller d static vs target peer) :
    run (ctx a s caller d static) (live rs tr vs)
      (Build.gate d.exact vs.length target (Build.destination d))
      [.uint] [Build.value d.exact vs.length] =
    if d.admissible a peer then run (ctx a s caller d static) (live rs tr vs)
      (Build.resolved d.exact vs.length target (Build.destination d))
      [.uint] [Build.value d.exact vs.length] else done rs tr [] := by
  have to := destination (a := a) (s := s) (caller := caller) (static := static) (vs := vs) d
  have addr := h.address.now
  have dest := to.now
  unfold ctx frame at addr dest
  simp only [Order.args] at addr dest
  cases he : d.exact <;>
    simp [Build.gate,run_demand,run_check,Expr.eval,addr,dest,ctx,frame,Term.who,
      Ambient.inject,Trade.Build.timestamp,Order.admissible,he,Order.args] <;>
    simp only [skipTest,← ite_and,Nat.pos_iff_ne_zero,ne_eq,and_assoc,and_left_comm,and_comm]

theorem gateBlock (h : Ready a s caller d static vs target peer) :
    Matches a s (run (ctx a s caller d static) (live rs tr vs)
      (Build.gate d.exact vs.length target (Build.destination d))
      [.uint] [Build.value d.exact vs.length])
      (resolved a s caller peer d static rs tr) := by
  rw [gated h]
  split
  · exact resolvedBlock h ‹_›
  · rename_i denied
    rw [resolved,ite_eq_right denied]
    exact Matches.done h.pre _ _ _ _

end FormalEVM.DSL.Exchange.Full.Route
