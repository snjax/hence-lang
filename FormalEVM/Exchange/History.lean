import FormalEVM.Exchange.Retention

namespace FormalEVM.Exchange
open World World.Execution
set_option maxRecDepth 14000
set_option maxHeartbeats 110000
attribute [local irreducible] amount method Token.arg EVM.read IR.StaticABI.Decodes EVM.keccak
  Token.balanceSlot Matches run Change

/-- Storage at the owner is threaded across invocations. Between frames
    balances, other contracts, original slots and the transaction's warm
    set may change. Rollback of the enclosing frame is explicit. -/
structure Invocation where
  entry : State
  frame : Frame
  receipt : Outcome
  keep : Bool

namespace Invocation
def before (q : Invocation) := project q.entry q.frame.owner
def after (q : Invocation) :=
  project (retain q.entry q.receipt q.keep) q.frame.owner

def Input (q : Invocation) (scope : LP.Scope) (owner : Address) : Prop :=
  q.frame.owner = owner ∧ Calls.precompile q.frame.codeAt = false ∧
  q.entry.ledger.code q.frame.codeAt = code ∧
  q.entry.ledger.balance q.frame.owner < EVM.modulus ∧
  ∀ m, Decodes m (Pure.input q.frame) → Uses scope (context q.entry q.frame) (Pure.input q.frame) m

def Explains (q : Invocation) (scope : LP.Scope) (s u : DSL.State) : Prop :=
  Matches scope q.entry q.frame s ∧ run q.entry q.frame = some q.receipt ∧
  Change q.entry q.frame s q.receipt q.keep u ∧
  Ready scope (retain q.entry q.receipt q.keep) q.frame.owner u
end Invocation

inductive Recorded (scope : LP.Scope) (owner : Address) :
    EVM.Storage.State → List Invocation → EVM.Storage.State → Prop where
  | nil {st} : Recorded scope owner st [] st
  | cons {st : EVM.Storage.State} {q : Invocation} {qs last} : q.Input scope owner → q.before.current = st.current →
      run q.entry q.frame = some q.receipt → Recorded scope owner q.after qs last →
      Recorded scope owner st (q::qs) last

inductive Audit (scope : LP.Scope) : DSL.State → List Invocation → DSL.State → Prop where
  | nil {s} : Audit scope s [] s
  | cons {s t last} {q : Invocation} {qs} : q.Explains scope s t → Audit scope t qs last →
      Audit scope s (q::qs) last

variable {scope : LP.Scope} {owner : Address} {s : DSL.State} {qs : List Invocation}
  {st last : EVM.Storage.State}

/-- All finite recorded histories, including bad ABI, insufficient gas,
    failed and successful child calls and discarded outer frames. -/
theorem history (v : DSL.Exchange.Valid s) (clean : DSL.Ambient.Clean s)
    (rep : Represents scope st s) (sep : LP.Separate scope)
    (trace : Recorded scope owner st qs last) :
    ∃ u, Audit scope s qs u ∧ DSL.Exchange.Valid u ∧ DSL.Ambient.Clean u ∧ Represents scope last u := by
  induction trace generalizing s with
  | nil => exact ⟨s,.nil,v,clean,rep⟩
  | @cons st q qs last input same ran _ ih =>
    obtain ⟨_,native,img,eth,used⟩ := input
    have ready : Ready scope q.entry q.frame.owner s := ⟨v,clean,rep.same same⟩
    have step := runtime native img eth clean v ready.rep sep used
    rcases step.progress ready q.keep with ⟨bad,_⟩ | ⟨a,t,eq,change,next⟩
    · rw [ran] at bad
      contradiction
    have identity := Option.some.inj (eq.symm.trans ran)
    subst a
    obtain ⟨u,proof,post⟩ := ih next.valid next.clean next.rep
    exact ⟨u,.cons ⟨step,ran,change,next⟩ proof,post⟩

theorem lifetime (sender gas : Nat) (access : EVM.Deployment.AccessList)
    (enough : 277827 + EVM.Deployment.accessFee access ≤ gas) (sep : LP.Separate scope)
    (trace : Recorded scope owner (EVM.Deployment.initial owner.val access) qs last) :
    EVM.Deployment.run init sender owner.val 0 gas access =
      .created code (EVM.Deployment.initial owner.val access) (277827 + EVM.Deployment.accessFee access) ∧
    ∃ u, Audit scope DSL.empty qs u ∧ DSL.Exchange.Valid u ∧
      DSL.Ambient.Clean u ∧ Represents scope last u := by
  obtain ⟨created,rep,v⟩ := deploy sender owner.val access gas enough scope
  exact ⟨created,history v DSL.Ambient.clean_empty rep sep trace⟩

end FormalEVM.Exchange
