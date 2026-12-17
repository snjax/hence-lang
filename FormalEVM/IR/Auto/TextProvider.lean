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

variable {σ scope : Type} {layout : List (Surface.FieldRead σ)}
    {field : σ → Nat} {p : TextSource scope} {l : TextLayout}
    {code peer : Bytes} {price fee : Nat} {accepts : EVM.Input → Prop}

def TextSource.Linked (p : TextSource scope) (code : Bytes) (accepts : EVM.Input → Prop)
    (peer : Bytes) (layout : List (Surface.FieldRead σ)) (field : σ → Nat) : Prop :=
  ∀ (live : scope) (s : DSL.State) (j : State) (f : Frame) (target : Address) (provider : σ),
    p.valid s → p.rep live (project j f.owner) s →
    World.Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = code →
    accepts (Pure.input f) → target.val = p.target s →
    World.Calls.precompile target = false → j.ledger.code target = peer →
    Surface.Represents layout provider (project j target) →
    Authorized (run j f) (¬ Gate.locked j target ∧ f.sender.val = field provider)

theorem TextSource.Complete.link
    (proof : p.Complete l code accepts price fee meter)
    (getter : GetterBinding peer layout field p.owner) :
    p.Linked code accepts peer layout field := by
  intro live s j f target provider valid rep native img accept addr external peerCode state
  obtain ⟨e,_,law⟩ := proof.execution
  have step := law live s j f valid rep native img accept
  split at step
  · obtain ⟨k,bad⟩ := step
    split at bad <;> exact ⟨_,bad,by intro; contradiction⟩
  obtain ⟨_,_,actual,_,_,id,q,env,pre,_,path⟩ := step
  have same : actual = target := Fin.ext (id.trans addr.symm)
  subst actual
  split at path
  · exact ⟨_,path,by intro; contradiction⟩
  have ledger : (StaticRead.entry q target).ledger = j.ledger := by
    change q.journal.ledger = _
    rw [pre]
    have eq := congrArg World.Calls.Journal.ledger (patch_project j f.owner)
    exact eq
  have storage : Surface.Represents layout provider (project (StaticRead.entry q target) target) := by
    unfold Surface.Represents project
    rw [ledger]
    exact state
  have child := getter (StaticRead.entry q target) (StaticRead.child q target (payload p.owner))
    provider (by rw [ledger]; exact peerCode) external rfl rfl storage
  have result := path.total child
  unfold Gate.locked at result ⊢
  rw [ledger,env] at result
  exact result

end FormalEVM.IR.Auto.Dynamic
