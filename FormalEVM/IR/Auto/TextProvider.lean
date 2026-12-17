import FormalEVM.IR.Auto.AddressGetter

/-! Discharge the optional-child branch of a guarded write, using a
    field in the provider's actual installed code and storage projection. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution World.Calls
set_option maxRecDepth 1800
set_option maxHeartbeats 280000
attribute [local irreducible] run Receipt QueryReceipt Gate.locked prefixCost
  stack Field.get

variable {j : State} {q : Process} {xs : List Nat} {ex : Exit}
    {effect : Writer.Effect} {meter : Writer.Meter} {out : Option Execution.Outcome}
    {target : Address} {args : Bytes} {who : Nat}

def Authorized (out : Option Execution.Outcome) (permission : Prop) : Prop :=
  ∃ a : Execution.Outcome, out = some a ∧ (a.exit.success = true → permission)

private theorem denied {fee : Nat} {P : Prop} (h : out = Gate.rejected j q fee) :
    Authorized out P := by
  unfold Gate.rejected at h
  split at h <;> exact ⟨_,h,by intro; contradiction⟩

theorem Receipt.total (h : Receipt j q ex xs effect meter out) :
    Authorized out (agrees q.env.sender ex = true) := by
  unfold Receipt at h
  split at h
  · rename_i ok
    dsimp only at h
    split at h <;> exact ⟨_,h,fun _ => ok⟩
  · exact denied h

theorem QueryReceipt.total
    (provider : AddressGetter (StaticRead.entry q target) (StaticRead.child q target args) who)
    (h : QueryReceipt j q target args xs effect meter out) :
    Authorized out (¬ Gate.locked (StaticRead.entry q target) target ∧ q.env.sender.val = who) := by
  unfold QueryReceipt at h
  split at h
  · exact ⟨_,h,by intro; contradiction⟩
  split at h
  · exact denied h
  obtain ⟨a,ran,_,auth⟩ := provider
  rw [ran] at h
  obtain ⟨_,_,receipt⟩ := h
  obtain ⟨o,done,ok⟩ := Receipt.total receipt
  refine ⟨o,done,fun success => ?_⟩
  obtain ⟨free,_,eq⟩ := (auth q.env.sender).mp (ok success)
  exact ⟨free,eq⟩

variable {σ : Type} {layout : List (Surface.FieldRead σ)}
    {field : σ → Nat}
    {code peer : Bytes} {price fee : Nat} {accepts : EVM.Input → Prop}

def Linked (code : Bytes) (accepts : EVM.Input → Prop)
    (key : Nat) (peer : Bytes) (layout : List (Surface.FieldRead σ)) (field : σ → Nat) : Prop :=
  ∀ (j : State) (f : Frame) (target : Address) (provider : σ),
    World.Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = code →
    accepts (Pure.input f) → (project j f.owner).current key = target.val →
    World.Calls.precompile target = false → j.ledger.code target = peer →
    Surface.Represents layout provider (project j target) →
    Authorized (run j f) (¬ Gate.locked j target ∧ f.sender.val = field provider)

theorem linkProvider {sig : DSL.Signature} {name : String} {a : DSL.Bounded.Action}
    {key startPC pc dst : Nat}
    (reader : Installed code accepts startPC price (fields a.params))
    (writes : InstalledWrites code accepts a name sig key price fee pc dst effect meter)
    (getter : GetterBinding peer layout field sig) :
    Linked code accepts key peer layout field := by
  intro j f target provider native img accept addr external peerCode state
  cases decoded : stack (f.data.drop 4) (fields a.params) [] with
  | none =>
    have invalid := reader j f native img accept
    unfold FrameResult at invalid
    rw [decoded] at invalid
    obtain ⟨k,bad⟩ := invalid
    split at bad <;> exact ⟨_,bad,by intro; contradiction⟩
  | some ys =>
    obtain ⟨q,_,same,env,_,_,_,_,path⟩ :=
      writes.2.2 j f native img accept ys decoded target addr
    split at path
    · exact ⟨_,path,by intro; contradiction⟩
    have ledger : (StaticRead.entry q target).ledger = j.ledger := same
    have storage : Surface.Represents layout provider (project (StaticRead.entry q target) target) := by
      unfold Surface.Represents project
      rw [ledger]
      exact state
    have child := getter (StaticRead.entry q target) (StaticRead.child q target (payload sig))
      provider (by rw [ledger]; exact peerCode) external rfl rfl storage
    have result := path.total child
    unfold Gate.locked at result ⊢
    rw [ledger,env] at result
    exact result

/-- In a linked deployment the caller's storage selects the provider.
    Other entries in the caller's storage need no representation hypothesis. -/
def Policy (accepts : EVM.Input → Prop) (key : Nat) (field : σ → Nat)
    (j : State) (f : Frame) (target : Address) (s : σ) : Prop :=
  accepts (Pure.input f) → (project j f.owner).current key = target.val →
  Authorized (run j f) (¬ Gate.locked j target ∧ f.sender.val = field s)

theorem Linked.policy {key : Nat} {ready : σ → EVM.Storage.State → Prop}
    (proof : Linked code accepts key peer layout field)
    (readable : ∀ {s st}, ready s st → Surface.Represents layout s st)
    (j : State) (f : Frame) (target : Address) (s : σ)
    (native : World.Calls.precompile f.codeAt = false) (img : j.ledger.code f.codeAt = code)
    (normal : World.Calls.precompile target = false) (deployed : j.ledger.code target = peer)
    (state : ready s (project j target)) :
    Policy accepts key field j f target s :=
  fun accept addr => proof j f target s native img accept addr normal deployed (readable state)

end FormalEVM.IR.Auto.Dynamic
