import Hence.IR.Auto.Batch.JournalFunding
import Hence.IR.Auto.Batch.MixedEstimates

/-! Lift a batch of branch-sensitive transfer estimates to the next paid
    journal entry. A prediction chooses the actual read and transfer path.
    It has access to the logical books and input only. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants.Moves
open World World.Execution ServiceReplay ProjectReplay AddressBook FrameProof
open Timed.Calls (MoveEstimate Mixed ReadPeer)
set_option maxHeartbeats 800000
attribute [local irreducible] World.Execution.run Creation.run

variable {Scope σ : Type} {peer : ReadPeer Scope}
  {pre : σ → EVM.Storage.State → Prop} {encode : σ → List Nat}
  {rt : Bytes} {router : Bucket.Plan} {ds : List (DSL.Fixed.Endpoint σ)}
  {owner : Address} {k : State} {s : σ} {mix : Mixed peer}
  {book : Timed.Calls.Books} {ledger : DSL.State} {multi : Bool}

def Next (encode : σ → List Nat) (multi : Bool) (mix : Mixed peer) (owner : Address)
    (book : Timed.Calls.Books) (ledger : DSL.State) (k : State) (s : σ)
    (d : DSL.Fixed.Endpoint σ) (b : MoveEstimate) :=
  NextResolved encode owner k d (fun _ => b.frame) fun i r =>
    let prog := Remote.program d s (i.credit k) i.frame
    ∃ methods, if multi then mix.Predict i.frame.owner r book ledger prog methods
               else Timed.Calls.PredictedMoves mix.peers mix.keys i.frame.owner r book prog methods

def Row (multi : Bool) (peer : ReadPeer Scope) (rt : Bytes) (router : Bucket.Plan)
    (pre : σ → EVM.Storage.State → Prop) (encode : σ → List Nat)
    (d : DSL.Fixed.Endpoint σ) (b : MoveEstimate) :=
  ∃ guard : σ → EVM.Storage.State → Prop, (∀ {a t}, pre a t → guard a t) ∧
    if multi then MoveEstimate.MixedChecked peer rt router guard encode d b
    else MoveEstimate.Checked rt router guard encode d b

theorem next {d : DSL.Fixed.Endpoint σ} {b : MoveEstimate}
    (closed : Coverage.Closed pre encode ds) (gated : Gate.Screened rt)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = rt)
    (start : pre s (project k owner)) (sender : owner.val ≠ 0)
    (initial : mix.Ready owner k book ledger) (write : d.header.view = false)
    (proof : Row multi peer rt router pre encode d b) :
    Next encode multi mix owner book ledger k s d b := by
  obtain ⟨guard,lift,cert⟩ := proof
  apply nextResolved closed gated native image start
  intro i r direct code normal hit allow ready rep depth predicted gas enough
  obtain ⟨methods,prediction⟩ := predicted
  have prepaid : mix.Ready i.frame.owner (i.credit k) book ledger := by
    rw [direct.2]
    exact ⟨creditReady initial.coins i,initial.apart,initial.other,initial.native,
      (congrFun (i.images k) mix.asset).trans initial.loaded,
      mix.stable _ _ _ initial.rep (congrFun (i.slots k) mix.asset)⟩
  have nz : i.frame.owner.val ≠ 0 := by rw [direct.2]; exact sender
  rw [write] at ready
  have funded : Remote.Reserve.Runs
      (fun gas => World.Execution.run (i.credit k) {i.frame with gas}) b.frame
      (Timed.Calls.Disposition.matchesOutcome i.frame.owner (i.credit k) (Remote.Sequence.Agrees encode d.header
        (project (i.credit k) i.frame.owner)) r) r.success := by
    cases multi <;> simp only [Bool.false_eq_true,↓reduceIte] at cert prediction
    · exact MoveEstimate.runs cert code normal hit allow ready (lift rep) prepaid.coins depth nz prediction
    · exact MoveEstimate.mixedRuns cert code normal hit allow ready (lift rep) prepaid depth nz prediction
  obtain ⟨o,ran,ok,post⟩ := funded gas enough
  exact ⟨o,ran,ok,predictedExit_of post (fun h => h.2.1)
    (fun h => h.2.2.2)⟩

abbrev Table (multi : Bool) (peer : ReadPeer Scope) (rt : Bytes) (router : Bucket.Plan)
    (pre : σ → EVM.Storage.State → Prop) (encode : σ → List Nat)
    (ds : List (DSL.Fixed.Endpoint σ)) :=
  Option {bs : List MoveEstimate // obligations (Row multi peer rt router pre encode) ds bs}

/-- A change of precondition erases to the original table. -/
def narrow {guard : σ → EVM.Storage.State → Prop}
    (src : Option {bs : List MoveEstimate // obligations
      (if multi then MoveEstimate.MixedChecked peer rt router guard encode
       else MoveEstimate.Checked rt router guard encode) ds bs})
    (lift : ∀ {a t}, pre a t → guard a t) : Table multi peer rt router pre encode ds :=
  let convert := fun bs (ok : obligations
      (if multi then MoveEstimate.MixedChecked peer rt router guard encode
       else MoveEstimate.Checked rt router guard encode) ds bs) =>
      show obligations (Row multi peer rt router pre encode) ds bs from by
    clear src
    induction ds generalizing bs with
    | nil => cases bs <;> exact ok
    | cons d tail ih =>
      cases bs with
      | nil => contradiction
      | cons =>
        refine ⟨⟨guard,lift,?_⟩,ih _ ok.2⟩
        cases multi <;> exact ok.1
  src.map fun pair => ⟨pair.val,convert _ pair.property⟩

def append {is js : List Nat}
    (x : Table multi peer rt router pre encode (pick ds is))
    (y : Table multi peer rt router pre encode (pick ds js)) :
    Table multi peer rt router pre encode (pick ds (is ++ js)) := do
  let ⟨xs,first⟩ ← x
  let ⟨ys,last⟩ ← y
  return ⟨xs ++ ys,by
    rw [show pick ds (is ++ js) = pick ds is ++ pick ds js from List.filterMap_append]
    clear x y
    generalize pick ds is = forX at first ⊢
    induction forX generalizing xs with
    | nil => cases xs with | nil => exact last | cons => contradiction
    | cons _ _ ih =>
      cases xs with
      | nil => contradiction
      | cons => exact ⟨first.1,ih _ first.2⟩⟩

theorem nextRows {selected : List (DSL.Fixed.Endpoint σ)} {bs : List MoveEstimate}
    (closed : Coverage.Closed pre encode ds) (gated : Gate.Screened rt)
    (native : World.Calls.precompile owner = false) (image : k.ledger.code owner = rt)
    (start : pre s (project k owner)) (sender : owner.val ≠ 0)
    (initial : mix.Ready owner k book ledger)
    (writes : selected.all (fun d => !d.header.view) = true)
    (rows : obligations (Row multi peer rt router pre encode) selected bs) :
    obligations (Next encode multi mix owner book ledger k s) selected bs := by
  induction selected generalizing bs with
  | nil => cases bs <;> exact rows
  | cons _ _ ih =>
    cases bs with
    | nil => contradiction
    | cons =>
      simp only [List.all_cons,Bool.and_eq_true] at writes
      exact ⟨next closed gated native image start sender initial (by simpa using writes.1) rows.1,ih writes.2 rows.2⟩
end Hence.IR.Auto.Batch.JournalReplay.Participants.Moves
