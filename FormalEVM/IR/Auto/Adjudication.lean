import FormalEVM.IR.Auto.Pricing

/-! Preserve the calling convention of the checked group, even when several
different methods share one proof mode. Remote certificates retain the
actual child executions and the gate obligations for each budget. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {d : Endpoint σ} {mode : Mode σ}
    {events : List Event} {encode : σ → List Nat} {a : σ}
    {j : State} {f : World.Frame} {ready : σ → Storage.State → Prop}

def Mode.localWrite : Mode σ → Bool
  | .getter _ | .query .. | .remote _ | .sequence _ => false
  | .write | .emit _ | .narrow | .guarded _ | .acknowledged _ => true

def Checked (encode : σ → List Nat) (d : Endpoint σ) (a : σ) (j : State) (f : World.Frame)
    (mode : Mode σ) : Prop :=
  match mode with
  | .remote _ => Remote.PricedReceipt j f (!d.header.view)
      (Remote.Agrees encode d.header (project j f.owner)) (Remote.program d a j f)
  | .sequence _ => Remote.Sequence.PricedReceipt j f
      (Remote.Sequence.Agrees encode d.header (project j f.owner)) (Remote.program d a j f)
  | _ => Metered j f mode.localWrite (Remote.program d a j f)

theorem Checked.metered (h : Checked encode d a j f mode) (localOnly : mode.calls = false) :
    Metered j f mode.localWrite (Remote.program d a j f) := by
  cases mode <;> first | exact h | contradiction

theorem Checked.progress {r : DSL.Fixed.Result σ} (h : Checked encode d a j f mode)
    (localOnly : mode.calls = false) (access : mode.localWrite = false ∨ f.readOnly = false)
    (accepts : Remote.program d a j f = .done r) :
    ∃ t cost need, Charge j f t (.returned (payload r.values)) cost need := by
  have bill := h.metered localOnly
  rw [accepts] at bill
  exact bill.progress access

theorem LinkedFrom.checkedIf {gated : Bool} (cert : LinkedFrom ready c p encode events mode d gated)
    (image : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (gate : mode.calls = true → ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (free : ¬ Gate.locked j f.owner)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (initial : ready a (project j f.owner)) : Checked encode d a j f mode := by
  have narrowWrite (g ack : Bool)
      (path : WidthGuard.LinkedFor c p (fun _ => ready) (Eventful.WithAck ack events encode) d ack g) :
      Metered j f true (Remote.program d a j f) := by
    obtain ⟨tests,_,linked⟩ := path
    have h := (linked j f a image native hit initial).2 free
    rw [ite_eq_left allow] at h
    split at h
    · exact Metered.emittedAs (ack := ack) (events := events) (encode := encode) h
    next invalid =>
      have fail : Remote.program d a j f = .fail :=
        ite_eq_right (show ¬ d.header.accepts (Surface.params d.header (World.Pure.input f)) = true
          from invalid)
      rw [fail]
      let cost := FixedEntry.fee p f d.header g + WidthGuard.charge (World.Pure.input f) tests + 5
      refine .rejected ⟨cost,cost,Nat.le_refl _,?_⟩
      intro gas
      have h' := (linked j {f with gas} a image native hit initial).2 free
      rw [show World.Pure.input {f with gas} = World.Pure.input f from rfl,
          ite_eq_left allow,ite_eq_right invalid] at h'
      exact h'.trans (by
        change (if gas < cost then some (⟨j,.exception,0,[]⟩ : Outcome)
          else some ⟨j,.reverted [],gas-cost,[]⟩) = _
        split <;> rfl)
  cases mode with
  | getter _ =>
    exact Metered.getter (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | query _ slots =>
    exact Metered.query (slots := slots) (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | write =>
    exact Metered.write (encode := encode) (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | emit _ =>
    exact Metered.emitted (events := events) (encode := encode) (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | narrow | guarded _ => exact narrowWrite true false cert
  | acknowledged _ => exact narrowWrite gated (WidthGuard.acknowledges d.header) cert.2
  | remote _ =>
    have h := (cert j f a image native (fun _ => gate rfl) hit initial).2 free
    rw [ite_eq_left allow] at h
    exact h
  | sequence _ =>
    have h := (cert.2 j f a image native (gate rfl) hit initial).2 free
    rw [ite_eq_left allow] at h
    exact h

theorem LinkedFrom.checked (cert : LinkedFrom ready c p encode events mode d)
    (image : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (gate : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (free : ¬ Gate.locked j f.owner)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (initial : ready a (project j f.owner)) : Checked encode d a j f mode :=
  cert.checkedIf image native (fun _ => gate) hit free allow initial

end FormalEVM.IR.Auto.Coverage
