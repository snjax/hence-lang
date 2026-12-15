import FormalEVM.IR.Auto.ServiceRefusal
import FormalEVM.IR.Auto.ServiceGuardPrefix

/-! A rejection after reading storage depends on the state used to choose
    a branch. Keep the ABI route, frame and replies tied to that call. -/
namespace FormalEVM
namespace DSL.Service

variable {p : Program} {e : Entry} {a : Ambient} {c : Context} {rs : List Answer}

/-- A rejected body also rejects through the entry's argument and payment checks. -/
theorem Entry.reject_of_body {payment : Nat}
    (stop : e.body.run e.outputs c {pending := rs} = reject rs) :
    e.execute payment c rs = reject rs := by
  simp only [Entry.execute,stop,ite_self]

/-- A valid program cannot shadow a service entry with an inherited method. -/
theorem Program.reject_of_entry {name : String} (valid : p.valid = true)
    (found : p.method name = some e)
    (stop : e.execute a.value {c with read := a.inject c.read} rs = reject rs) :
    p.execute (.named name) a c rs = reject rs := by
  unfold Program.method at found
  have h := List.find?_some found
  have label : e.name = name := eq_of_beq h
  have base := (IR.Auto.ServiceGuardPrefix.selectEntry valid (List.mem_of_find?_eq_some found)).1
  rw [label] at base
  simp only [Program.execute,base,Program.method,found]
  exact stop

end DSL.Service

namespace IR.Auto.ServiceReplay
open DSL.Service World.Execution
open DSL.Exchange.Full.Liquidity (frame)

variable {p : Program} {j : State} {f : World.Frame} {st : DSL.State}
  {name : String} {args : List Nat} {e : Entry}

/-- State-specific counterpart of Rejected. The caller relates st to the
    EVM journal using its own representation predicate. -/
def RejectedAt (p : Program) (j : State) (f : World.Frame) (st : DSL.State) : Prop :=
  let d := snapshot (start j f)
  let key := ServiceRoute.route p (World.Pure.input f)
  refused j f ∧ ∀ answers,
    let c := frameArgs d f.readOnly st key.2
    p.execute key.1 (frameEnv d) c answers = DSL.Service.reject answers ∧
    ((frameEnv d).Valid → DSL.Ambient.Clean st → p.base.contract.invariant ((frameEnv d).inject st) →
      ∀ o t, p.admits key.1 (frameEnv d) c answers o t ↔
        answers = [] ∧ o = ⟨.failure .empty,[]⟩ ∧ t = st)

theorem Rejected.atState (h : Rejected p j f) (st : DSL.State) : RejectedAt p j f st :=
  ⟨h.1,h.2 st⟩

theorem RejectedAt.of {target : Target} (valid : p.valid = true)
    (key : ServiceRoute.route p (World.Pure.input f) = (target,args))
    (evm : refused j f)
    (source : ∀ rs, let d := snapshot (start j f)
      p.execute target (frameEnv d) (frameArgs d f.readOnly st args) rs = DSL.Service.reject rs) :
    RejectedAt p j f st := by
  unfold RejectedAt
  rw [key]
  refine ⟨evm,fun rs => ⟨source rs,?_⟩⟩
  intro fit clean pre o t
  exact Program.refused (o:=o) (t:=t) valid fit clean
    (c:=frameArgs (snapshot (start j f)) f.readOnly st args)
    (decide_eq_true f.sender.isLt) pre (source rs)

theorem RejectedAt.entry (valid : p.valid = true)
    (key : ServiceRoute.route p (World.Pure.input f) = (.named name,args))
    (found : p.method name = some e) (evm : refused j f)
    (stop : ∀ rs, e.execute f.value
      (frame (frameEnv (snapshot (start j f))) st f.sender.val args f.readOnly) rs =
        DSL.Service.reject rs) :
    RejectedAt p j f st :=
  RejectedAt.of valid key evm fun rs => Program.reject_of_entry valid found (stop rs)

theorem RejectedAt.body (valid : p.valid = true)
    (key : ServiceRoute.route p (World.Pure.input f) = (.named name,args))
    (found : p.method name = some e) (evm : refused j f)
    (stop : ∀ rs, e.body.run e.outputs
      (frame (frameEnv (snapshot (start j f))) st f.sender.val args f.readOnly) {pending := rs} =
        DSL.Service.reject rs) :
    RejectedAt p j f st :=
  RejectedAt.entry valid key found evm fun rs => Entry.reject_of_body (stop rs)

/-- The ABI evidence carried by a selected endpoint supplies its exact
    argument list. Trailing bytes are immaterial. -/
theorem RejectedAt.decoded {ts : List DSL.Ty} (valid : p.valid = true)
    (long : 4 ≤ (World.Pure.input f).data.length)
    (selected : ∃ xs, ServiceRoute.route p (World.Pure.input f) = (.named name,xs) ∧
      decode ts (((World.Pure.input f).data.drop 4).map UInt8.toNat) = some xs)
    (found : p.method name = some e) (evm : refused j f)
    (stop : ∀ rs, e.body.run e.outputs
      (frame (frameEnv (snapshot (start j f))) st f.sender.val
        (ServiceRoute.values (World.Pure.input f).data 4 ts.length) f.readOnly) {pending := rs} =
        DSL.Service.reject rs) :
    RejectedAt p j f st := by
  obtain ⟨xs,key,decoded⟩ := selected
  rw [(ServiceRoute.decode_iff long).mp decoded |>.2.2] at key
  exact RejectedAt.body valid key found evm stop

end IR.Auto.ServiceReplay
end FormalEVM
