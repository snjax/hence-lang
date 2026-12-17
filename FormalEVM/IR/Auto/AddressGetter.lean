import FormalEVM.IR.Auto.TextExecution
import FormalEVM.IR.Auto.Reads

/-! Link a static authorization query to the installed image and storage of
    its provider. The gate is checked even on reads, before selector dispatch.
    An observed answer can only reveal the specified address while unlocked. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution World.Calls
set_option maxRecDepth 2400
set_option maxHeartbeats 170000
attribute [local irreducible] Wire.decode EVM.write run EVM.read Gate.Tariff

/-- A provider has no child calls, always terminates, and has no accepted
    answer while locked. Only successful, canonical answers can authorize. -/
def AddressGetter (j : State) (f : Frame) (who : Nat) : Prop :=
  ∃ a : Execution.Outcome, run j f = some a ∧ a.observed = [] ∧
    (∀ sender, agrees sender a.exit = true ↔
      ¬ Gate.locked j f.owner ∧ a.exit.success = true ∧ sender.val = who)

private theorem replyAgrees {who : Nat} {p : Prop} {data : Bytes}
    (decoded : Wire.decode .address (.returned data) = .value who)
    (ok : p) (sender : Address) :
    agrees sender (.returned data) = true ↔
      p ∧ Exit.success (.returned data) = true ∧ sender.val = who := by
  unfold agrees
  rw [decide_eq_true_eq]
  simp only [decoded, Wire.Decoded.reply, DSL.Reply.returned.injEq,
    Exit.success, ok, true_and, eq_comm]

private theorem wordReply {who : Nat} (width : who < 2^160) :
    Wire.decode .address (.returned (EVM.write 32 who)) = .value who := by
  simpa only [List.append_nil] using
    Wire.decode_word (t := .address) (by decide) (n := who) (decide_eq_true width) []

theorem AddressGetter.fromTariff {j : State} {f : Frame} {who cap : Nat} {t : EVM.Storage.State}
    (width : who < 2^160) (free : ¬ Gate.locked j f.owner)
    (bill : Gate.Tariff j f cap false (EVM.write 32 who) t) :
    AddressGetter j f who := by
  obtain ⟨cost,need,_,_,paid⟩ := bill.current
  split at paid
  · exact ⟨_,paid,rfl, fun _ => by simp [agrees,Wire.decode,Wire.Decoded.reply,Exit.success]⟩
  · exact ⟨_,paid,rfl, fun sender => replyAgrees (wordReply width) free sender⟩

theorem AddressGetter.locked {j : State} {f : Frame} {who d : Nat}
    (gate : Gate.Installed (j.ledger.code f.codeAt) d)
    (native : World.Calls.precompile f.codeAt = false) (busy : Gate.locked j f.owner) :
    AddressGetter j f who := by
  refine ⟨_,gate.run_locked native busy,?_⟩
  unfold Gate.refusal
  split <;> exact ⟨rfl, fun _ => by simp [agrees,Wire.decode,Wire.Decoded.reply,busy]⟩

variable {σ : Type} {layout : List (Surface.FieldRead σ)} {field : σ → Nat}
    {sig : DSL.Signature} {code : Bytes} {j : State} {target : Address}

/-- Common interface for synthesized no-argument getters, independent
    of the calldata layout or proof strategy of the calling contract. -/
def GetterBinding (code : Bytes) (layout : List (Surface.FieldRead σ))
    (field : σ → Nat) (sig : DSL.Signature) : Prop :=
  ∀ (j : State) (f : Frame) (s : σ), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false → f.data = payload sig → f.value = 0 →
    Surface.Represents layout s (project j f.owner) → AddressGetter j f (field s)

theorem GetterBinding.ofTariff {d tag cap : Nat}
    (selector : EVM.read 4 (payload sig) = tag)
    (gate : Gate.Installed code d)
    (checked : ∀ (j : State) (f : Frame) (s : σ),
      j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
      Region.sig (Pure.input f) = tag → Region.allowed 4 (Pure.input f) →
      ¬ Gate.locked j f.owner → Surface.Represents layout s (project j f.owner) →
      ∃ t : EVM.Storage.State, t.current = (project j f.owner).current ∧
        Gate.Tariff j f cap false (EVM.write 32 (field s)) t)
    (width : ∀ s st, Surface.Represents layout s st → field s < 2^160) :
    GetterBinding code layout field sig := by
  intro j f s img native data value rep
  by_cases busy : Gate.locked j f.owner
  · exact AddressGetter.locked (img.symm ▸ gate) native busy
  have hit : Region.sig (Pure.input f) = tag := by
    change EVM.read 4 f.data = tag
    rw [data,selector]
  have allow : Region.allowed 4 (Pure.input f) :=
    ⟨value, show 4 ≤ f.data.length by rw [data,payload,EVM.write_length]; exact Nat.le_refl _⟩
  obtain ⟨_,_,paid⟩ := checked j f s img native hit allow busy rep
  exact AddressGetter.fromTariff (width s _ rep) busy paid

end FormalEVM.IR.Auto.Dynamic
