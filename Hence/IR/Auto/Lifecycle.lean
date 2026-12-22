import Hence.IR.Auto.WorldProperty
import Hence.IR.Auto.Footprint
import Hence.IR.Auto.Extension
import Hence.Proof.Activate

/-! From an installed Auto image to all finite series of direct, entered frames.
    Transaction openings may reset the journal between any two invocations.
    The caller supplies the creation envelope and the frame budgets. -/
namespace Hence.IR.Auto.Lifecycle
open World World.Execution Proof.Account
variable {d : DSL.Contract} {l : Layout} {c : Bytes}

def direct (a : Address) (f : Frame) := f.owner = a ∧ f.codeAt = a

def anchor (a : Address) : Frame := ⟨a,a,a,0,[],0,false⟩

/-- Bind the model transition, output, suffix and physical write guarantees
    to the very same receipt. Failure leaves the logical state unchanged. -/
def Step (d : DSL.Contract) (l : Layout) (c : Bytes) (j : State) (x : DSL.State)
    (f : Frame) (o : Outcome) (y : DSL.State) : Prop :=
  WorldSpec d l j f ∧ Auto.Explains d l j f o ∧ WorldPost d l c j f o ∧
    Footprint d l j f o ∧ Extension.SameReceipt d j f ∧
    DSL.Property.History d x y ∧ (o.exit.success = false → y = x)

def All (d : DSL.Contract) (l : Layout) (c : Bytes) (a : Address) (j : State) (x : DSL.State) :=
  let linked := WorldProperty.Linked d l c (anchor a)
  ∀ calls : List Invocation, (∀ i ∈ calls, direct a i.frame) →
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Execution.Explains linked (Step d l c) calls j x receipts final last ∧ linked final last

theorem histories (rt : Runtime d l c) (plan : StorageMap d l) (ext : Extension.Transparent d c)
    {a : Address} {j : State} {x : DSL.State}
    (ready : WorldProperty.Linked d l c (anchor a) j x) : All d l c a j x := by
  intro calls same
  refine explainSeries ?_ ?_ ready same
  · rintro s z ⟨ok,rfl⟩ op
    exact WorldProperty.Follows.enter (i := ⟨anchor a,some op⟩) ⟨rfl,rfl,fun _ => plan.stable⟩ ok
  · rintro s z f ⟨ok,rfl⟩ ⟨own,code⟩
    have pre := ok.reframe (g := f) own code
    obtain ⟨o,ran,post⟩ := rt.receipt pre
    refine ⟨o,WorldProperty.read l (anchor a) o.pending,ran,
      ⟨rt.world pre,rt.explains pre ran,post,rt.footprint plan pre ran post,
        ext.receipt rt pre,?_,fun fail => by rw [post.rollback fail]⟩,
      post.ready.reframe own.symm code.symm,rfl⟩
    simpa only [WorldProperty.read,own,anchor] using rt.worldStepHistory pre ran post

theorem published (rt : Runtime d l c) (plan : StorageMap d l) (ext : Extension.Transparent d c)
    (ledger : Calls.Ledger Accounts) {a : Address} {s : EVM.Storage.State}
    (normal : Calls.precompile a = false) (good : Good d l s) :
    All d l c a (publish ledger a c s) (state l s) := by
  have same : s.current = (project (publish ledger a c s) a).current := by simp [project,publish]
  have eq := plan.stable.same same
  apply histories rt plan ext
  refine ⟨⟨normal,?_,?_,?_,?_⟩,eq⟩
  · simp [anchor,publish]
  · simpa [EVM.Storage.State.Valid,anchor,publish] using good.1
  · simpa [EVM.Storage.State.Valid,anchor,project,publish] using good.1
  · exact eq ▸ good.2

def Starts (d : DSL.Contract) (l : Layout) (init c : Bytes)
    (creator target : Address) (ledger : Calls.Ledger Accounts)
    (access : EVM.Deployment.AccessList) (initial : DSL.State → Prop) : Prop :=
  ∃ bound, ∀ gas ≥ bound, ∃ s paid,
    EVM.Deployment.run init creator.val target.val 0 gas access = .created c s paid ∧
    launch init ledger creator target gas access = some (publish ledger target c s) ∧
    initial (state l s) ∧ All d l c target (publish ledger target c s) (state l s)

end Hence.IR.Auto.Lifecycle
