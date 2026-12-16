import FormalEVM.Market.FrameGas
import FormalEVM.IR.Auto.ServiceActivation
import FormalEVM.Market.InputCoverage
import FormalEVM.World.CodeProbe

/-! From the checked Exchange bytes to an ordered execution of input frames.
    All observations, including failures, use the same witness and receipts. -/
namespace FormalEVM.Market.Replay
open IR IR.Auto DSL.Exchange.Full World World.Execution
variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope}

def Witness.execution (w : Witness) (raw : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (p : DSL.Service.Program) (live : LP.Scope) :=
  ServiceReplay.ExecutionHistory boot body base total p (Inputs live) (StateAt p live)
    (Applied raw w p live) DSL.empty w.protection (w.funded raw body p)

theorem Checked.execution (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    w.execution actions boot body base total p live :=
  (h.stateHistory src sep).execute h.opcodes (h.allOutcomes src sep) Applied.result
    ((h.stateHistory src sep).reverts (h.classifiedRule src sep)) (h.fundedHistory src sep)

def Witness.journal (w : Witness) (raw : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (p : DSL.Service.Program) (live : LP.Scope) :=
  ServiceReplay.JournalHistory boot body base total p (Inputs live) (StateAt p live)
    (Applied raw w p live) DSL.empty w.protection (w.funded raw body p)

theorem Checked.journal (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    w.journal actions boot body base total p live :=
  (h.stateHistory src sep).executeJournal h.opcodes (h.allOutcomes src sep) Applied.result
    ((h.stateHistory src sep).reverts (h.classifiedRule src sep)) (h.fundedHistory src sep) StateAt.same

/-- The cheap source checks precede any concrete interpreter steps. The
    prefix budget is a verifier parameter only. It never changes frame gas. -/
def Witness.detect (w : Witness) (p : DSL.Service.Program) (fuel : Nat) (j : State) (f : Frame) :=
  w.closedInput p j f || World.Execution.Coverage.Probe.checks fuel j f

def Witness.supported (w : Witness) (p : DSL.Service.Program) (table : List EVM.Bytes)
    (j : State) (f : Frame) :=
  (∃ fuel, w.detect p fuel j f = true) ∨
    (World.Execution.Coverage.UsesImages table j f ∧ World.Execution.Coverage.Ordinary j f)

theorem Checked.detected (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live)
    {fuel : Nat} : ServiceReplay.Sufficient body (Inputs live) (StateAt p live)
      (fun j f => w.detect p fuel j f = true) := by
  intro j f s img fit st ok
  rcases Bool.or_eq_true_iff.mp ok with cheap | probed
  · exact h.inputChildren src sep img fit st cheap
  · exact World.Execution.Coverage.Probe.children probed

/-- The finite image list can be empty for requests discharged by the
    input checker. For other requests only reached code matters. -/
def Witness.active (w : Witness) (raw : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (p : DSL.Service.Program) (live : LP.Scope) :=
  ∀ table : List EVM.Bytes, table.all World.Execution.Coverage.accepts = true →
    ServiceReplay.ActiveHistory boot body base total p (Inputs live) (StateAt p live)
      (Applied raw w p live) DSL.empty w.protection (w.funded raw body p)
      (w.supported p (body :: table))

theorem Checked.active (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live) :
    w.active actions boot body base total p live := by
  intro table checked
  apply (h.stateHistory src sep).activate (h.journal src sep) h.safety src (h.stateStep src sep) StateAt.same
  intro j f a img fit st test
  rcases test with ⟨_,detected⟩ | known
  · exact h.detected src sep img fit st detected
  · exact ServiceReplay.Sufficient.images h.opcodes checked img fit st known

theorem Required.execution {lp exchange} (h : Required lp exchange actions boot body base total)
    (src : DSL.Service.Translation actions (dependencies lp exchange) p) :
    ∃ raw w, Sources lp exchange actions raw ∧
      ∀ {live}, LP.Separate live → Witness.execution w raw boot body base total p live ∧
        Witness.journal w raw boot body base total p live ∧ Witness.active w raw boot body base total p live := by
  obtain ⟨raw,w,sources,checked,_,_⟩ := h.checked
  have translated := sources.translation.mp src
  exact ⟨raw,w,sources,fun {_} sep => ⟨checked.execution translated sep,checked.journal translated sep,
    checked.active translated sep⟩⟩

/-- The exported trust report covers the proof of execution as well as
    the compiler witness from which it was obtained. -/
structure Certified (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    : Prop extends Required lp exchange actions boot body base total where
  executes : ∀ {p}, DSL.Service.Translation actions (dependencies lp exchange) p →
    ∃ raw w, Sources lp exchange actions raw ∧
      ∀ {live}, LP.Separate live → Witness.execution w raw boot body base total p live ∧
        Witness.journal w raw boot body base total p live ∧ Witness.active w raw boot body base total p live

theorem Required.certify {lp exchange} (h : Required lp exchange actions boot body base total) :
    Certified lp exchange actions boot body base total :=
  ⟨h,fun {_} src => h.execution src⟩
end FormalEVM.Market.Replay
