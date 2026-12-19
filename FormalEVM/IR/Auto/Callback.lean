import FormalEVM.IR.Auto.StrictHistory
import FormalEVM.World.GateStatic

/-! Derive the callback policy from the same classification used for the DSL
    step. This includes observed calls discarded by an enclosing revert. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Fixed FrameProof

variable {σ : Type} {guarded : Bool} {p : Bucket.Plan} {encode : σ → List Nat}
    {ds : List (Endpoint σ)} {a b : σ} {j : State} {f : World.Frame} {o : Outcome}

namespace Coverage
variable {gs : List (Group σ)}

/-- A partition of all observations into static calls made by the owner.
    Each tree, including any recursion, sees the ledger at the owner's entry. -/
inductive SnapshotCalls (j : State) (owner : World.Address) : List Observation → Prop where
  | nil : SnapshotCalls j owner []
  | snoc {obs entry} {child : World.Frame} {out : Outcome}
      (prior : SnapshotCalls j owner obs) (sender : child.sender = owner)
      (actual : run entry child = some out)
      (root : Gate.Snapshot j.ledger entry child out)
      (tree : Watched (Gate.Snapshot j.ledger) entry (start entry child) out) :
      SnapshotCalls j owner
        (obs ++ (⟨.staticCall,child,out.exit,out.gasLeft⟩ :: out.observed))

theorem SnapshotCalls.extend {Q : Remote.Postcondition σ}
    {obs : List Observation} {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    (h : Remote.Handles j f false Q obs prog (some o))
    (prior : SnapshotCalls j f.owner obs) : SnapshotCalls j f.owner o.observed := by
  generalize eq : some o = out at h
  induction h with
  | exhausted | denied | returned => cases eq; exact prior
  | deep _ _ _ ih => exact ih prior eq
  | unsupported => contradiction
  | @answered obs req resume p target out _ site _ actual _ _ ih =>
    have tree := Gate.staticRun actual rfl
    have base : (StaticRead.entry p target).ledger = j.ledger := site.state
    rw [base] at tree
    exact ih (.snoc prior site.owner actual tree.1 tree.2) eq

/-- Only a view linked through the static read backend can expose a snapshot.
    Sequences with foreign effects always require the entry lock. -/
def Mode.snapshot (h : Header) : Mode σ → Bool
  | .remote _ => h.view
  | _ => false

def Reentry (ds : List (Endpoint σ)) (gs : List (Group σ))
    (j : State) (f : World.Frame) (o : Outcome) : Prop :=
  o.observed = [] ∨ (¬ Gate.locked j f.owner ∧ ∃ d ∈ ds, Hit f d ∧ Allows f d ∧
    ∃ g ∈ gs, d ∈ pick ds g.indices ∧ g.mode.calls = true ∧
      if g.mode.snapshot d.header then SnapshotCalls j f.owner o.observed
      else ∀ v ∈ o.observed, Gate.Blocked f.owner v)

/-- No gas floor and no success premise. Unsupported executions do not
    produce a receipt, so they cannot be presented as a rejection. -/
theorem Classification.reentry (h : Classification p ds gs encode j a f guarded)
    (actual : run j f = some o) : Reentry ds gs j f o := by
  have quiet {t exit cost need} (bill : Charge j f t exit cost need) : Reentry ds gs j f o := by
    rcases bill.current actual with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact .inl rfl
  cases h with
  | busy _ bill | unknown _ _ bill | malformed _ _ _ _ bill => exact quiet bill
  | @selected free d mem hit allow g group member checked =>
    cases calls : g.mode.calls with
    | true =>
      refine .inr ⟨free,d,mem,hit,allow,g,group,member,calls,?_⟩
      generalize g.mode = mode at calls checked ⊢
      cases mode with
      | sequence _ =>
        exact Remote.Sequence.Receipt.guarded (gas := f.gas)
          (Remote.Sequence.PricedReceipt.receipt checked) (Remote.Sequence.PricedReceipt.strict checked) actual
      | remote _ =>
        have strict := Remote.PricedReceipt.strict checked
        have receipt := Remote.PricedReceipt.receipt checked f.gas
        simp only [actual] at receipt
        cases isView : d.header.view <;> simp only [Mode.snapshot,isView,Bool.not_true,
          Bool.not_false,Bool.false_eq_true,↓reduceIte] at receipt ⊢
        · exact receipt.guarded (strict (by simp [isView])) (by simp)
        · exact SnapshotCalls.extend receipt .nil
      | _ => contradiction
    | false =>
      have priced := checked.metered calls
      generalize Remote.program d a j f = prog at priced
      cases priced with
      | staticViolation _ _ failure =>
        cases Option.some.inj (actual.symm.trans failure)
        exact .inl rfl
      | rejected bill | explained _ bill | returned _ _ bill =>
        obtain ⟨_,_,charge⟩ := bill
        exact quiet charge

theorem Reentry.blocked (h : Reentry ds gs j f o)
    (mutating : ∀ d ∈ ds, Hit f d → d.header.view = false) :
    ∀ v ∈ o.observed, Gate.Blocked f.owner v := by
  rcases h with quiet | ⟨_,d,mem,hit,_,g,_,_,_,policy⟩
  · simp [quiet]
  have locked : g.mode.snapshot d.header = false := by
    cases g.mode <;> simp [Mode.snapshot,mutating d mem hit]
  simpa only [locked,Bool.false_eq_true,↓reduceIte] using policy

theorem StrictStep.reentry (step : StrictStep p ds gs encode j a f o b) : Reentry ds gs j f o :=
  step.classified.reentry step.actual

end Coverage
end FormalEVM.IR.Auto
