import FormalEVM.IR.Auto.Batch.PairNetwork
import FormalEVM.IR.Auto.Batch.PairRoles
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
          (Remote.Sequence.PricedReceipt.receipt checked) actual
      | remote _ =>
        have receipt := Remote.PricedReceipt.receipt checked f.gas
        simp only [actual] at receipt
        cases isView : d.header.view <;> simp only [Mode.snapshot,isView,Bool.not_true,
          Bool.not_false,Bool.false_eq_true,↓reduceIte] at receipt ⊢
        · exact receipt.guarded (by simp)
        · exact SnapshotCalls.extend receipt .nil
      | _ => contradiction
    | false =>
      have priced := checked.metered calls
      generalize Remote.program d a j f = prog at priced
      cases priced with
      | staticViolation _ _ failure =>
        cases Option.some.inj (actual.symm.trans failure)
        exact .inl rfl
      | rejected bill | returned _ _ bill =>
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

/-- Attach a per-call assertion without changing the journal, including
    the entry state after opening a new transaction. -/
theorem withReentry {link : State → σ → Prop}
    {step : State → σ → World.Frame → Outcome → σ → Prop}
    {calls : List Invocation} {receipts : List Outcome} {final : State}
    (extract : ∀ {j a f o b}, step j a f o b → Reentry ds gs j f o)
    (path : Explains link step calls j a receipts final b) :
    Explains link (fun k x frame out y => step k x frame out y ∧ Reentry ds gs k frame out)
      calls j a receipts final b := by
  induction path with
  | nil h => exact .nil h
  | cons pre entry actual checked _ ih => exact .cons pre entry actual ⟨checked,extract checked⟩ ih

end Coverage

namespace Batch
open Coverage ServiceReplay
variable {events : List Event} {pairs : σ → Nat → Nat → Nat} {gs : List (Group σ)}
    {ready : σ → Storage.State → Prop} {qs : List RecordedCall}

theorem PairHistory.ReceiptAt.reentry
    (h : PairHistory.ReceiptAt guarded p events encode pairs ds gs j a f o b) :
    Reentry ds gs j f o :=
  h.classified.reentry h.actual

namespace PairHistory

/-- On the domain of Total or WithRoles, the same executed series carries
    the DSL transitions and the callback guarantees, even on failure. -/
def Callbacks (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (guarded : Bool := true)
    (roles : Option ((σ → List Nat) × List Bytes) := none) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    let images := fun x => if x = request.addr then code else peers.code x
    (match roles with
     | none => SupportedSeries request.addr code (Ready live slots pairs safe) ds gs images calls
     | some (targets,tokens) =>
        ∀ a, Timed.invoke ctor request (decode plan.types.length data) = .done a →
          Remote.pins images (targets a) tokens = true) →
    ∃ a b receipts final, Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls (Creation.activate request.addr runtime s peers op) = some (receipts,final) ∧
      let linked := Linked request.addr images code (Ready live slots pairs safe)
      Explains (match roles with
        | none => linked
        | some (targets,_) => fun t z => linked t z ∧ targets z = targets a)
        (fun k x frame out y =>
          ReceiptAt guarded p events slots pairs ds (groups gs r w) k x frame out y ∧
          Reentry ds (groups gs r w) k frame out)
        calls (Creation.activate request.addr runtime s peers op) a receipts final b

theorem Total.reentry {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {safe : σ → Prop} {r w : List Nat}
    (h : Total boot code plan ctor encode pairs safe p events ds gs r w guarded) :
    Callbacks boot code plan ctor encode pairs safe p events ds gs r w guarded := by
  intro request data runtime s fee peers op calls live deployed native direct sep scope images world
  obtain ⟨_,_,_,a,b,receipts,final,source,_,_,_,ran,path,_⟩ :=
    h peers op calls live deployed native direct sep scope world
  exact ⟨a,b,receipts,final,source,ran,withReentry ReceiptAt.reentry path⟩

abbrev RoleCallbacks (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (tokens : List Bytes) :=
  Callbacks boot code plan ctor slots pairs safe p events ds gs r w true (some (targets,tokens))

theorem WithRoles.reentry {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {safe : σ → Prop} {r w : List Nat} {targets : σ → List Nat} {tokens : List Bytes}
    (h : WithRoles boot code plan ctor encode pairs safe p events ds gs r w targets tokens) :
    RoleCallbacks boot code plan ctor encode pairs safe p events ds gs r w targets tokens := by
  intro request data runtime s fee peers op calls live deployed native direct sep scope images pins
  obtain ⟨_,_,_,a,b,receipts,final,source,_,_,_,ran,path,_⟩ :=
    h peers op calls live deployed native direct sep scope pins
  exact ⟨a,b,receipts,final,source,ran,withReentry ReceiptAt.reentry path⟩

end PairHistory

theorem PairNetwork.Path.reentry
    (h : PairNetwork.Path ready (fun q x y => PairHistory.ReceiptAt guarded p events encode
      pairs ds gs q.entry x q.frame q.receipt y) a qs b) :
    ∀ q ∈ qs, Reentry ds gs q.entry q.frame q.receipt := by
  induction h with
  | nil => simp
  | cons _ step _ _ ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact step.reentry
    · exact ih _ tail

theorem Timed.FixedNetwork.Path.reentry
    (h : Timed.FixedNetwork.Path p ds gs encode ready a qs b) :
    ∀ q ∈ qs, Reentry ds gs q.entry q.frame q.receipt := by
  induction h with
  | nil => simp
  | cons _ _ step _ _ _ ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact step.reentry
    · exact ih _ tail

end Batch
end FormalEVM.IR.Auto
