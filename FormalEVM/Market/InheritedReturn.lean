import FormalEVM.IR.Auto.ServiceReturn
import FormalEVM.Market.Selection
import FormalEVM.Exchange.LocalSpec

/-! Reuse the inherited method receipt after a service is recompiled. The
    extension's dispatch must select exactly the inherited arguments, and
    ambient injection must commute with the inherited state transition. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution
open ServiceReplay (Returned)
set_option maxRecDepth 20000
set_option maxHeartbeats 500000

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {j : State} {f : Frame} {s t : DSL.State} {o : Outcome}
  {m : Exchange.Method} {r : QuoteReplay.Route}

theorem Chosen.inheritedArgs {i : EVM.Input} {d : DSL.Method}
    (c : Chosen p i (ServiceRoute.endpoint d)) :
    ServiceRoute.route p i = (.named d.name, StaticABI.args d i) := by
  obtain ⟨xs,key,dec⟩ := c.args
  rw [(ServiceRoute.args_iff (d := d) c.long).mp dec |>.2.2] at key
  exact key

theorem Checked.localReturned (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p)
    (mem : m ∈ GetterReplay.methods ∨ m ∈ UpdateReplay.methods)
    (c : Chosen p (Pure.input f) (ServiceRoute.endpoint (Exchange.method m)))
    (dec : Exchange.Decodes m (Pure.input f))
    (env : (Exchange.ambient j f).Valid) (valid : DSL.Exchange.Valid s)
    (pre : DSL.Ambient.Clean s) (post : DSL.Ambient.Clean t)
    {n tr} (model : Exchange.admits s (context j f) (Pure.input f) m ⟨.success n,tr⟩ t)
    (bytes : o.exit = .returned (Exchange.output m n)) :
    Returned p j f s o t := by
  obtain ⟨checked,shape⟩ := h.program src
  have lc : Exchange.localCall m := by
    unfold Exchange.localCall
    cases m <;> first | decide | exact absurd mem (by decide)
  have who : (context j f).caller < 2^160 := f.sender.isLt
  have spec := (Exchange.local_iff lc dec who valid).mp model
  refine Returned.inherited checked (by rw [shape]; exact DSL.Exchange.valid)
    c.inheritedArgs (by rw [shape]; exact Exchange.found m) dec.2.1.1
    (n := n) (trace := tr) (replies := []) ?_ bytes
  rw [shape]
  refine ⟨env,pre,post,?_⟩
  change Exchange.admits ((Exchange.ambient j f).inject s) (context j f) (Pure.input f) m
    ⟨.success n,tr⟩ ((Exchange.ambient j f).inject t)
  rw [Exchange.local_iff lc dec who (valid.inject env),Exchange.injectLocal,← spec]
  rfl

theorem Checked.quoteReturned (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p)
    (lookup : DSL.Exchange.contract.method r.method.name = some r.method)
    (c : Chosen p (Pure.input f) (ServiceRoute.endpoint r.method))
    (allowed : ¬ ServiceReplay.denied p (Pure.input f))
    {n v tr} (model : (Exchange.ambient j f).admits DSL.Exchange.contract r.method.name
      {sender:=f.sender.val,args:=[EVM.read 32 (f.data.drop 4)],read:=s,static:=f.readOnly}
      [.returned n] ⟨.success v,tr⟩ s)
    (bytes : o.exit = .returned (EVM.write 32 v)) :
    Returned p j f s o s := by
  obtain ⟨checked,shape⟩ := h.program src
  have found : p.base.contract.method r.method.name = some r.method := by rw [shape]; exact lookup
  have member : r.method ∈ p.base.contract.methods := List.mem_of_find?_eq_some found
  have dec := c.decodeInherited allowed member
  have shape' : r.method.inputs = [.uint] ∧ r.method.output = .uint := by
    cases r with
    | mk _ d e _ _ _ => cases d <;> cases e <;> exact ⟨rfl,rfl⟩
  refine Returned.inherited checked (by rw [shape]; exact DSL.Exchange.valid)
    c.inheritedArgs found dec.2.1.1 (n := v) (trace := tr) (replies := [.returned n]) ?_ ?_
  · rw [shape,StaticABI.args,shape'.1]
    exact model
  · rw [shape'.2,ite_eq_right (by decide)]
    exact bytes

end FormalEVM.Market.Replay
