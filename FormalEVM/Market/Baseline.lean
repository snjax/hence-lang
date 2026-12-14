import FormalEVM.Market.Admission
import FormalEVM.Market.LocalSpec
import FormalEVM.Exchange.Runtime

namespace FormalEVM.Market
open World World.Execution
open Exchange
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

/-- A frame in the installed pool. The key hypotheses only concern the
    finite set of LP positions being represented. -/
structure Ready (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) : Prop where
  ordinary : Calls.precompile f.codeAt = false
  img : j.ledger.code f.codeAt = code
  direct : f.codeAt = f.owner
  fit : (ambient j f).Valid
  valid : DSL.Exchange.Valid s
  clean : DSL.Ambient.Clean s
  rep : Represents live (project j f.owner) s
  separate : LP.Separate live
  used : ∀ m, Decodes m (Pure.input f) → Uses live (context j f) (Pure.input f) m

variable {live : LP.Scope} {j : State} {f : Frame} {s : DSL.State} {xs : List Nat} {m : Method}

attribute [local irreducible] Quote.Agreement LocalAgreement method IR.StaticABI.Decodes quoteMethod
def BaseAgreement (live : LP.Scope) (j : State) (f : Frame) (s : DSL.State) (m : Method) :=
  (localCall m ∧ LocalAgreement live j f m s) ∨
  ∃ d e, ∃ token : Address, m = quoteMethod d e ∧ DSL.Exchange.token s = token.val ∧
    Quote.Agreement j f s token d e

theorem Ready.base (h : Ready live j f s) (free : j.ledger.state.transient f.owner 0 = 0)
    (a : Allowed f (.base m) xs) : BaseAgreement live j f s m := by
  have ok := a.base.1
  by_cases localMethod : localCall m
  · exact .inl ⟨localMethod,localAgreement h.ordinary h.img free h.fit.balance localMethod ok
      h.valid h.clean h.rep h.separate (h.used m ok)⟩
  obtain ⟨d,e,eq⟩ := outside m localMethod
  have decoded := Eq.mp (congrArg (fun k => Decodes k (Pure.input f)) eq) ok
  exact .inr ⟨d,e,⟨DSL.Exchange.token s,h.valid.metadata.token⟩,eq,rfl,
    Quote.agreement (d:=d) (e:=e) h.ordinary h.img free h.fit.balance decoded
      h.valid h.clean h.rep⟩

def Rejects (j : State) (f : Frame) (s : DSL.State) (target : DSL.Service.Target) (xs : List Nat) :=
  ∀ rs out t, DSL.Exchange.Full.program.guardedAdmits false false target (ambient j f)
    {sender:=f.sender.val,args:=xs,read:=s,static:=f.readOnly} rs out t ↔
      rs = [] ∧ out = ⟨.failure .empty,[]⟩ ∧ t = s

theorem Ready.rejects {target : DSL.Service.Target} (h : Ready live j f s)
    (stop : Denied j f target xs) : Rejects j f s target xs :=
  stop.agrees h.fit h.valid h.clean

end FormalEVM.Market
