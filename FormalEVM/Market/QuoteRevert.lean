import FormalEVM.IR.Auto.ServiceInheritedRevert
import FormalEVM.IR.Auto.ServiceQuoteRevert
import FormalEVM.Market.BaseResult
import FormalEVM.Market.InheritedReturn

namespace FormalEVM.Market.Replay
open IR IR.Auto World World.Execution DSL.Exchange.Full
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
attribute [local irreducible] run project EVM.read

theorem Checked.quoteRevert {actions boot body base total w p live j f s r o bs}
    (h : Checked actions boot body base total w) (src : DSL.Service.Translation actions imports p)
    (mem : r ∈ w.quotes) (c : Chosen p (Pure.input f) (ServiceRoute.endpoint r.method))
    (allowed : ¬ ServiceReplay.denied p (Pure.input f)) (img : ServiceReplay.Installed body j f)
    (free : ¬ Gate.locked j f.owner) (env : (Exchange.ambient j f).Valid)
    (rep : Exchange.Represents live (project j f.owner) s) (valid : DSL.Exchange.Valid s)
    (clean : DSL.Ambient.Clean s) (ran : run j f = some o) (stop : o.exit = .reverted bs) :
    ServiceReplay.SourceRevert p j f s o bs .snapshot := by
  obtain ⟨ok,baseEq⟩ := h.program src
  let token : Address := ⟨DSL.Exchange.token s,valid.metadata.token⟩
  have found : p.base.contract.method r.method.name = some r.method := by
    rw [baseEq,h.quoteLookup mem]
  have dec := c.decodeInherited allowed (List.mem_of_find?_eq_some found)
  have inputs : r.method.inputs = [.uint] := by
    cases r with
    | mk _ d e _ _ _ => cases d <;> cases e <;> rfl
  have size := dec.2.1
  rw [StaticABI.size,inputs] at size
  rw [h.quotes.quotes r mem j f token img.image img.native dec.1 rep.token env.balance] at ran
  obtain ⟨empty,rs,tr,trace,failed⟩ := ServiceQuotes.receipt_reverted
    free size ran stop (s:=(Exchange.ambient j f).inject s) rfl rfl rfl
  unfold ServiceReplay.SourceRevert
  rw [c.inheritedArgs,StaticABI.args,inputs]
  refine ⟨empty,rs.map .abi,tr.map DSL.Service.liftEffect,trace,?_⟩
  have inv : p.base.contract.invariant ((Exchange.ambient j f).inject s) := by
    rw [baseEq]; exact (valid.inject env).pre
  refine DSL.Service.Program.inheritedRevert ok env clean (decide_eq_true f.sender.isLt)
    inv found dec.2.1.1 ?_
  intro extra
  have exec := DSL.Exchange.quote_exec (caller:=f.sender.val) (static:=f.readOnly)
    (valid.inject env) (EVM.read_lt 32 (f.data.drop 4)) r.direction r.exact (rs ++ extra)
  rw [failed] at exec
  split
  next empty => rw [ite_eq_left empty] at exec; exact exec
  next more => rw [ite_eq_right more] at exec; exact exec

end FormalEVM.Market.Replay
