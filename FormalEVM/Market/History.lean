import FormalEVM.Market.Behavior
import FormalEVM.Market.Boot
import FormalEVM.Exchange.History

namespace FormalEVM.Market
open World World.Execution
open Exchange (Represents Decodes Uses)
set_option maxRecDepth 32000
set_option maxHeartbeats 400000
attribute [local irreducible] run project

def Input (q : Exchange.Invocation) (scope : LP.Scope) (owner : Address) : Prop :=
  q.frame.owner = owner ∧ Calls.precompile q.frame.codeAt = false ∧
  q.entry.ledger.code q.frame.codeAt = code ∧
  q.frame.codeAt = q.frame.owner ∧ (Exchange.ambient q.entry q.frame).Valid ∧
  ∀ m, Decodes m (Pure.input q.frame) → Uses scope (context q.entry q.frame) (Pure.input q.frame) m

def Verified (q : Exchange.Invocation) (scope : LP.Scope) (s u : DSL.State) :=
  Conforms scope q.entry q.frame s ∧ run q.entry q.frame = some q.receipt ∧
    Explains scope q.entry q.frame s q.receipt q.keep u

def Runtime := ∀ {live j f s}, Ready live j f s → Conforms live j f s

inductive Recorded (scope : LP.Scope) (owner : Address) :
    EVM.Storage.State → List Exchange.Invocation → EVM.Storage.State → Prop where
  | nil {st} : Recorded scope owner st [] st
  | cons {st : EVM.Storage.State} {q : Exchange.Invocation} {qs last} : Input q scope owner → q.before.current = st.current →
      run q.entry q.frame = some q.receipt → Recorded scope owner q.after qs last →
      Recorded scope owner st (q::qs) last

inductive Audit (scope : LP.Scope) : DSL.State → List Exchange.Invocation → DSL.State → Prop where
  | nil {s} : Audit scope s [] s
  | cons {s t last} {q : Exchange.Invocation} {qs} : Verified q scope s t → Audit scope t qs last →
      Audit scope s (q::qs) last

variable {scope : LP.Scope} {owner : Address} {s : DSL.State} {qs : List Exchange.Invocation}
  {st last : EVM.Storage.State}

/-- All finite recorded histories, including bad ABI, insufficient gas,
    failed and successful child calls and discarded outer frames. -/
theorem iterate (verify : Runtime) (v : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Represents scope st s) (sep : LP.Separate scope)
    (trace : Recorded scope owner st qs last) :
    ∃ u, Audit scope s qs u ∧ DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Represents scope last u := by
  induction trace generalizing s with
  | nil => exact ⟨s,.nil,v,clean,rep⟩
  | @cons st q qs last input same ran _ ih =>
    obtain ⟨_,native,img,direct,fit,used⟩ := input
    have h : Ready scope q.entry q.frame s :=
      ⟨native,img,direct,fit,v,clean,rep.same same,sep,used⟩
    have step := verify h
    obtain ⟨u,post⟩ := step.advances h ran q.keep
    obtain ⟨z,history,ok⟩ := ih post.2.valid post.2.clean post.2.rep
    exact ⟨z,.cons ⟨step,ran,post⟩ history,ok⟩

end FormalEVM.Market
