import FormalEVM.Market.FrameGas
import FormalEVM.IR.Auto.ServiceActivation
import FormalEVM.Market.InputCoverage
import FormalEVM.IR.Auto.ServicePreflight
import FormalEVM.Market.LiveInputs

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

/-- The only inputs to a finite activation check. The runtime, owner,
    touched allowance pairs, storage and outcomes are derived. -/
structure Batch where
  before : Calls.Ledger Accounts
  sender : Address
  nonce : Nat
  gas : Nat
  access : EVM.Deployment.AccessList := []
  inputs : List ServiceReplay.Request := []

def Batch.owner (b : Batch) := EVM.Create.address b.sender b.nonce
def Batch.frames (b : Batch) := b.inputs.map fun i => i.frame

def Witness.preflight (w : Witness) (body : EVM.Bytes) (base total : Nat)
    (p : DSL.Service.Program) (b : Batch) (fuel : Nat) : Bool :=
  let a := b.owner
  let j := Proof.Account.publish b.before a body (EVM.Deployment.initial a.val b.access)
  decide (b.nonce < 2^64 - 1 ∧ Calls.precompile a = false ∧ Proof.Account.vacant b.before a ∧
    max base total + EVM.Deployment.accessFee b.access ≤ b.gas) &&
    keysOk b.frames && ServiceReplay.preflight a fuel (admitsFrame b.frames) (w.closedInput p) j b.inputs

def Witness.result (w : Witness) (raw : List Nat) (boot body : EVM.Bytes) (total : Nat)
    (p : DSL.Service.Program) (b : Batch) : Prop :=
  let live := scopeOf b.frames
  ServiceReplay.ActiveResult boot body total p (StateAt p live) (Applied raw w p live)
    DSL.empty w.protection (w.funded raw body p) b.before b.sender b.nonce b.gas b.access b.inputs

def Witness.verified (w : Witness) (raw : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (p : DSL.Service.Program) : Prop :=
  ∀ b fuel, w.preflight body base total p b fuel = true → w.result raw boot body total p b

theorem Witness.verifyBatch
    (active : ∀ {live}, LP.Separate live → w.active actions boot body base total p live) :
    w.verified actions boot body base total p := by
  intro b fuel test
  simp only [preflight,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨nonce,native,free,enough⟩,keys⟩,pass⟩ := test
  apply active (keysOk.sound keys) [] rfl b.before b.sender b.nonce b.gas b.access b.inputs
    nonce native free enough
  exact ServiceReplay.preflight.sound admitsFrame.sound (fun h => .inl ⟨fuel,h⟩) pass

theorem Checked.verified (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) : w.verified actions boot body base total p :=
  Witness.verifyBatch (fun sep => h.active src sep)

/-- Include parsing in the check. A rejected source cannot discharge an
    implication by making its translation premise uninhabited. -/
def Witness.replay (w : Witness) (lp exchange actions : List Nat) (body : EVM.Bytes)
    (base total : Nat) (b : Batch) (fuel : Nat) :=
  match DSL.Service.parse actions (dependencies lp exchange) with
  | .ok p => w.preflight body base total p b fuel
  | .error _ => false

def Replayed (lp exchange actions : List Nat) (boot body : EVM.Bytes) (base total : Nat)
    (b : Batch) : Prop :=
  ∃ raw w p, Sources lp exchange actions raw ∧ Checked raw boot body base total w ∧
    DSL.Service.Translation actions (dependencies lp exchange) p ∧
    Witness.result w raw boot body total p b

theorem Checked.replay {lp exchange raw b fuel}
    (h : Checked raw boot body base total w) (sources : Sources lp exchange actions raw)
    (test : w.replay lp exchange actions body base total b fuel = true) :
    Replayed lp exchange actions boot body base total b := by
  unfold Witness.replay at test
  split at test
  next p parsed =>
    have src : DSL.Service.Translation actions (dependencies lp exchange) p :=
      ⟨by rw [parsed]; rfl⟩
    exact ⟨raw,w,p,sources,h,src,h.verified (sources.translation.mp src) b fuel test⟩
  next => contradiction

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

theorem Certified.verified {lp exchange} (h : Certified lp exchange actions boot body base total)
    (src : DSL.Service.Translation actions (dependencies lp exchange) p) :
    ∃ raw w, Sources lp exchange actions raw ∧ Witness.verified w raw boot body base total p := by
  obtain ⟨raw,w,sources,run⟩ := h.executes src
  exact ⟨raw,w,sources,Witness.verifyBatch (fun sep => (run sep).2.2)⟩

end FormalEVM.Market.Replay
