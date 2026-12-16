import FormalEVM.IR.Auto.LocalEffect

/-! No case split on method indices. Each proof mode contributes its own
operational semantics and obtains the same composable transition. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {d : Endpoint σ} {mode : Mode σ} {ready : σ → Storage.State → Prop}
    {a : σ} {j : State} {f : World.Frame} {o : Outcome}

theorem LinkedFrom.effectIf {gated : Bool} (cert : LinkedFrom ready c p encode events mode d gated)
    (image : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (gate : mode.calls = true → ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (free : ¬ Gate.locked j f.owner)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (initial : ready a (project j f.owner)) (fits : Fits encode a (project j f.owner))
    (actual : run j f = some o) : Effect encode j f (Remote.program d a j f) o := by
  have narrowWrite (g ack : Bool)
      (path : WidthGuard.LinkedFor c p (fun _ => ready) (Eventful.WithAck ack events encode) d ack g) :
      Effect encode j f (Remote.program d a j f) o := by
    obtain ⟨tests,_,linked⟩ := path
    have h := (linked j f a image native hit initial).2 free
    rw [ite_eq_left allow] at h
    split at h
    · exact Effect.emittedAs (ack := ack) (events := events) actual free h
    · exact Effect.refused actual h
  cases mode with
  | getter _ =>
    exact Effect.getter actual free fits (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | query _ slots =>
    exact Effect.query (slots := slots) actual free fits (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | write =>
    exact Effect.write actual free (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | emit _ =>
    exact Effect.emitted (events := events) actual free (by
      simpa only [allow,↓reduceIte] using (cert j f a image native hit initial).2 free)
  | narrow | guarded _ => exact narrowWrite true false cert
  | acknowledged _ => exact narrowWrite gated (WidthGuard.acknowledges d.header) cert.2
  | remote _ =>
    have h := (cert j f a image native (fun _ => gate rfl) hit initial).2 free
    rw [ite_eq_left allow] at h
    have receipt := h f.gas
    simp only [actual] at receipt
    exact Effect.remote (d := d) receipt free
  | sequence _ =>
    have h := (cert.2 j f a image native (gate rfl) hit initial).2 free
    rw [ite_eq_left allow] at h
    have receipt := h f.gas
    simp only [actual] at receipt
    exact Effect.sequence (d := d) receipt free

theorem LinkedFrom.effect (cert : LinkedFrom ready c p encode events mode d)
    (image : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (gate : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
    (free : ¬ Gate.locked j f.owner)
    (allow : Region.allowed d.header.size (World.Pure.input f))
    (initial : ready a (project j f.owner)) (fits : Fits encode a (project j f.owner))
    (actual : run j f = some o) : Effect encode j f (Remote.program d a j f) o :=
  cert.effectIf image native (fun _ => gate) hit free allow initial fits actual

/-- The state after any supported invocation. The failure case includes
invalid ABI envelopes, a busy transient lock, and insufficient gas. -/
inductive Step (ds : List (Endpoint σ)) (encode : σ → List Nat)
    (j : State) (a : σ) (f : World.Frame) (o : Outcome) : σ → Prop where
  | abort (failed : o.exit.success = false) (rollback : o.pending = j) : Step ds encode j a f o a
  | commit {d : Endpoint σ} (mem : d ∈ ds)
      (selected : Region.sig (World.Pure.input f) = FixedEntry.tag d.header)
      (free : ¬ Gate.locked j f.owner)
      (allow : Region.allowed d.header.size (World.Pure.input f))
      (tr : Transcript) (r : DSL.Fixed.Result σ)
      (path : (Remote.program d a j f).replay tr = some (.success r))
      (output : o.exit = .returned (payload r.values))
      (change : Applied encode (project j f.owner) r.state (project o.pending f.owner))
      (release : o.pending.ledger.state.transient f.owner 0 = 0) :
      Step ds encode j a f o r.state

theorem Complete.step (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (image : j.ledger.code f.codeAt = c)
    (direct : f.codeAt = f.owner)
    (initial : ready a (project j f.owner)) (fits : Fits encode a (project j f.owner))
    (actual : run j f = some o) : ∃ b, Step ds encode j a f o b := by
  have native : World.Calls.precompile f.codeAt = false := by
    cases h : World.Calls.precompile f.codeAt
    · rfl
    · simp [World.Execution.run,h] at actual
  obtain ⟨locked,dispatch⟩ := ok.dispatch j f image native
  by_cases busy : Gate.locked j f.owner
  · have eq := (Option.some.inj (actual.symm.trans (locked busy)))
    rw [eq,Gate.refusal]
    split <;> exact ⟨_,.abort rfl rfl⟩
  rcases dispatch busy with ⟨_,miss⟩ | ⟨d,mem,hit,_,selected⟩
  · rw [actual] at miss
    split at miss <;> cases miss <;> exact ⟨_,.abort rfl rfl⟩
  split at selected
  next allow =>
    obtain ⟨g,_,_,cert⟩ := selected.fromReady supply
    obtain ⟨rows,router⟩ := ok.routed
    have gate : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest :=
      ⟨_,by rw [← direct,image]; exact GatedBucket.installed router.router⟩
    cases cert.effect image native gate hit busy allow initial fits actual with
    | abort error rollback => exact ⟨_,.abort error rollback⟩
    | commit tr r path out change release =>
      exact ⟨_,.commit mem hit busy allow tr r path out change release⟩
  · rw [actual] at selected
    split at selected <;> cases selected <;> exact ⟨_,.abort rfl rfl⟩

end FormalEVM.IR.Auto.Coverage
