import FormalEVM.IR.Auto.ServicePaymentReplay
import FormalEVM.IR.Auto.ServiceSuccess
import FormalEVM.IR.Auto.ServiceRouteResolution

/-! Recover preconditions of the continuation that produced a successful
    execution. Instrument a replaceable continuation only in the proof.
    The runtime, gas charges and external observations are unchanged. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution ServiceReplay
open World hiding Bytes
open DSL.Service (Imports Program)
open Market Exchange
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 550000

noncomputable def protect (valid : Prop) (result : Option Outcome) : Option Outcome :=
  if valid then result else none

theorem protect_true {valid : Prop} {result : Option Outcome} (h : valid) :
    protect valid result = result := ite_eq_left h

theorem protect_success {valid : Prop} {result : Option Outcome} {o : Outcome}
    (eq : protect valid result = some o) : valid ∧ result = some o := by
  unfold protect at eq
  split at eq
  · exact ⟨by assumption,eq⟩
  · contradiction

macro "recover_continuation " path:ident " with " ok:ident : tactic =>
  `(tactic|
    (repeat' first
      | (payment_op $path is Gate.rejected; exact (impossibleRejection $path $ok).elim)
      | (payment_op $path is some; exact (impossibleExit $path $ok rfl).elim)
      | (payment_op $path is protect
         obtain ⟨valid,step⟩ := protect_success $path
         exact ⟨_,_,_,valid,step⟩)
      | (payment_op $path is Option.bind
         obtain ⟨_,_,$path:ident⟩ := Option.bind_eq_some_iff.mp $path)
      | split at $path:ident))

namespace ServiceRoutes
variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver find query collect reject gas : Nat} {hs : List Header} {rs : List Decoder}
  {hops : List Hop} {sites : Sites} {settlements : Settlements} {r : Hop}
  {j : State} {f : World.Frame} {p : Process} {token factory : Address} {o : Outcome}

theorem EntryPath.outcome_success {path : EntryPath r code reject find} {k : Continue}
    {pre : Process → Address → Address → Prop}
    (eq : path.outcome j p gas factory (fun b a t => protect (pre b a t) (k b a t)) = some o)
    (ok : o.exit.success = true) :
    ∃ b a t, pre b a t ∧ k b a t = some o := by
  simp only [EntryPath.outcome, EntryPath.guarded, ServiceFind.search, Market.Exact.low] at eq
  recover_continuation eq with ok

theorem Resolution.success
    (cert : Resolution raw deps code q ts receiver hs rs hops find sites query collect settlements gas)
    {prog : Program} (src : DSL.Service.Translation raw deps prog) (mem : r ∈ hops)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (hit : Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < modulus)
    (slot : (project j f.owner).current 0 = token.val)
    (reg : r.lookup = true → (project j f.owner).current Find.slot = factory.val)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    ∃ h ∈ hs, h.matchesSource prog ts r.endpoint = true ∧
      h.accepts (snapshot (start j f)) = true ∧ ¬ Gate.locked j f.owner ∧
      ∃ b peer to, Ready code sites j f r token peer to b ∧ eval j b = some o := by
  obtain ⟨h,hm,matched,_,entry⟩ := cert.methods src r mem j f token factory img native hit owner cash slot reg
    (fun b a t => protect (Ready code sites j f r token a t b) (eval j b))
    (by intro b a t atSite; rw [protect_true atSite])
  obtain ⟨⟨accepted,_⟩,free,g,_,finish⟩ := entry.success ran ok
  exact ⟨h,hm,matched,accepted,free,EntryPath.outcome_success
    (pre := fun b a t => Ready code sites j f r token a t b) (k := fun b _ _ => eval j b) finish ok⟩

end ServiceRoutes
end FormalEVM.IR.Auto
