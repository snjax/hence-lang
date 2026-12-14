import FormalEVM.Stable.ExactLogs
import FormalEVM.Stable.SwapReceipt

namespace FormalEVM.Stable.Trade
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 14000

/-- The transfer of the input precedes the transfer of the output and
    the pool event. Amounts are expressed in each token's native units. -/
theorem Receipt.exactLogs {k : Scopes} {z : System} {d : Route} {p : Process}
    {v : Nat} {m : EVM.Bytes} {out : Outcome} (h : Receipt k z d p v m out)
    (loc : AtPool p.env) :
    out.pending.ledger.state.logs = p.journal.ledger.state.logs ++
      [transferLog d.input p.env.sender.val 257 (dx p.env),
       transferLog d.output 257 p.env.sender.val (Setup.output d z.pool v),
       swapLog 257 p.env.sender.val d.input d.output (dx p.env)
         (Setup.output d z.pool v) (Setup.charge d z.pool v)] := by
  obtain ⟨q,u,w,proof⟩ := h
  have paid := proof.paid
  unfold Paid at paid
  rw [proof.logs,paid.exactLogs,loc.fixed,listed_val (inputListed d),listed_val (outputListed d),
    List.append_assoc]
  rfl

end FormalEVM.Stable.Trade
