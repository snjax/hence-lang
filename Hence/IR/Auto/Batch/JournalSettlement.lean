import Hence.IR.Auto.Batch.JournalLocal
import Hence.IR.Auto.Batch.ReadBudgets
import Hence.IR.Auto.Batch.MoveBudgets

/-! Combine tables produced by independent forecast engines. The methods can
be reordered or extended. Coverage and the settlement guarantee use the
same indices, even when a table is empty. -/
namespace Hence.IR.Auto.Batch.JournalReplay.Participants
open World World.Execution FrameProof Timed.Calls ServiceReplay ProjectReplay

/-- Check multiplicity as well as membership. No sorting or native evaluation
is required to certify the generated row indices. -/
def coversRows (n : Nat) (parts : List (List Nat)) : Bool :=
  parts.flatten.length == n && (List.range n).all parts.flatten.contains

theorem allRows {α : Type} {ds : List α} {parts : List (List Nat)} {P : α → Prop}
    (cover : coversRows ds.length parts = true)
    (each : ∀ ids ∈ parts, ∀ d ∈ pick ds ids, P d) : ∀ d ∈ ds, P d := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
  have hit : i ∈ parts.flatten := by
    unfold coversRows at cover
    rw [Bool.and_eq_true] at cover
    exact List.contains_iff_mem.mp (List.all_eq_true.mp cover.2 i
      (List.mem_range.mpr hi))
  obtain ⟨ids,member,atRow⟩ := List.mem_flatten.mp hit
  exact each ids member _ (List.mem_filterMap.mpr ⟨i,atRow,List.getElem?_eq_getElem hi⟩)

variable {σ : Type} {owner : Address} {k : State} {s : σ}
    {i : Request} {d : DSL.Fixed.Endpoint σ} {encode : σ → List Nat}

/-- The actual journal step must exist. A rejection restores the credited
world before fee settlement. An exceptional exit also consumes the frame
budget. Stronger postconditions for successful calls stay in each table. -/
def Settled (k : State) (i : Request) : Prop :=
  ∃ o, driveJournal k [i] = some ([i.record k o], i.settle k o) ∧
    match o.exit with
    | .returned _ => True
    | .reverted _ => o.pending = i.credit k
    | .exception => o.pending = i.credit k ∧ o.gasLeft = 0
    | .refused => False

theorem Settled.ofLocal {b : Local.Budget} (row : NextLocal owner k s d b)
    (allowed : NextResolved.envelope owner k d i 0) : Settled k i := by
  obtain ⟨direct,fresh,pay,write,hit,allow,_⟩ := allowed
  obtain ⟨t,e,cost,need,_,model,_,settled⟩ := row i direct fresh pay write hit allow
  refine ⟨_,settled,?_⟩
  by_cases low : i.frame.gas < need
  · rw [ite_eq_left low]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right low]
    unfold Local.Matches at model
    split at model <;> simp_all

private theorem predicted {o : Outcome} {r : Disposition σ}
    (model : PredictedExit encode i.frame.owner (i.credit k) r o)
    (exec : driveJournal k [i] = some ([i.record k o], i.settle k o)) : Settled k i := by
  refine ⟨o,exec,?_⟩
  cases r <;> obtain ⟨a,b⟩ := model <;> simp [a,b]

theorem Settled.ofRead {rate : DSL.Fixed.Header → Nat} {r : Disposition σ}
    (row : ReadForecast.ReceiptsAt encode rate k i r) : Settled k i := by
  obtain ⟨o,exec,⟨_,model⟩|⟨entry,failed,gas,_⟩|⟨entry,failed,_⟩⟩ := row
  · exact predicted model exec
  · exact ⟨o,exec,by rw [failed]; exact ⟨entry,gas⟩⟩
  · exact ⟨o,exec,by rw [failed]; exact entry⟩

theorem Settled.ofMove {r : Disposition σ}
    (row : MoveForecast.ReceiptsAt encode k i r) : Settled k i := by
  obtain ⟨o,exec,⟨_,model⟩|⟨entry,failed,gas,_⟩|⟨entry,failed,_⟩⟩ := row
  · exact predicted model exec
  · exact ⟨o,exec,by rw [failed]; exact ⟨entry,gas⟩⟩
  · exact ⟨o,exec,by rw [failed]; exact entry⟩

variable {init rt : Bytes} {pre : σ → EVM.Storage.State → Prop}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {token : Address} {books : List Book} {requests : List Request}

/-- Each method is available after every covered direct prefix. The owner
and sender must be in the checked book. No lower bound on frame gas. -/
def RowSettles (init rt : Bytes) (encode : σ → List Nat) (pre : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root) (token : Address)
    (books : List Book) (requests : List Request) (d : DSL.Fixed.Endpoint σ) :=
  PrefixResult init rt encode pre peers txs roots token books requests fun who _ owner k _ =>
    owner.val ∈ who → ∀ i : Request, i.frame.sender.val ∈ who →
      NextResolved.envelope owner k d i 0 → Settled k i

theorem PrefixResult.row
    {claim : List Nat → List RecordedCall → Address → State → σ → Prop}
    (history : PrefixResult init rt encode pre peers txs roots token books requests claim)
    (next : ∀ who qs owner k s, claim who qs owner k s → owner.val ∈ who →
      ∀ i : Request, i.frame.sender.val ∈ who → NextResolved.envelope owner k d i 0 → Settled k i) :
    RowSettles init rt encode pre peers txs roots token books requests d := by
  obtain ⟨a,trace,last,image,ran,active,root,domain,all⟩ := history
  refine ⟨a,trace,last,image,ran,active,root,domain,?_⟩
  intro who ready xs direct
  specialize all who ready xs direct
  generalize inspect a.entry xs = result at all ⊢
  obtain ⟨qs,k⟩ := result
  intro inside
  obtain ⟨s,valid,exactState,ok⟩ := all inside
  exact ⟨s,valid,exactState,next who qs _ _ s ok⟩

theorem settleLocalRow {ds : List (DSL.Fixed.Endpoint σ)} {bs : List Local.Budget}
    (rows : obligations (NextLocal owner k s) ds bs) (member : d ∈ ds)
    (env : NextResolved.envelope owner k d i 0) : Settled k i := by
  induction ds generalizing bs with
  | nil => contradiction
  | cons _ _ ih =>
    cases bs with
    | nil => contradiction
    | cons =>
      rcases List.mem_cons.mp member with rfl|tail
      · exact Settled.ofLocal rows.1 env
      · exact ih rows.2 tail

end Hence.IR.Auto.Batch.JournalReplay.Participants
