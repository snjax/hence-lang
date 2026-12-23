import Hence.IR.Auto.Batch.MoveShortfall
import Hence.IR.Auto.Progress

/-! Classify a freshly opened journal request using a projected sequence of calls.
The checker infers the schedule directly from the DSL without a price table. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
open World.Execution DSL.Fixed FrameProof JournalReplay.Participants
attribute [local irreducible] World.Execution.run
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {σ : Type} {owner : World.Address} {k : State} {s : σ}
  {ds : List (Endpoint σ)} {ids : List Nat}
  {i : ServiceReplay.Request} {r : Disposition σ}
  {pre : σ → EVM.Storage.State → Prop} {encode : σ → List Nat}
  {rt : EVM.Bytes} {router : Bucket.Plan} {groups : List (Coverage.Group σ)} {events : List Event}
  {Scope : Type} {peer : ReadPeer Scope} {mix : Mixed peer} {oracle : Oracle peer}

/-- Forecast a mutable endpoint against the logical books at entry. No lower
gas bound is imposed. Reached handlers for failed calls need a different rule. -/
def allGas (dom : Domain mix) (snapshot : Snapshot mix oracle) (owner : World.Address)
    (k : State) (s : σ) (ds : List (Endpoint σ)) (ids : List Nat) (i : ServiceReplay.Request) :
    Option (Disposition σ) := do
  let tag := Region.sig (World.Pure.input i.frame)
  let rows := pick ds ids
  let index ← rows.findIdx? (fun d : Endpoint σ => tag == FixedEntry.tag d.header)
  let d ← rows[index]?
  if d.header.view then none else
    NextResolved.check owner k d (fun _ => 0) i
      ((predict dom true i.frame.owner snapshot
        (checked (Remote.program d s (i.credit k) i.frame))).bind (fun p => result p.out))

/-- A DSL outcome, a parent debit failure, or a revert after an underfunded
child. A failed transaction always restores the credited entry, even after
successful earlier writes by other contracts. -/
def ReceiptsAt (encode : σ → List Nat) (k : State) (i : ServiceReplay.Request) (r : Disposition σ) :=
  let j := i.credit k
  let f := i.frame
  ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
    ((o.exit.success = r.success ∧ PredictedExit encode f.owner j r o) ∨
      (o.pending = j ∧ o.exit = .exception ∧ o.gasLeft = 0 ∧
        Remote.Sequence.Short j f j (fun gas => World.Execution.run j {f with gas}) f.gas) ∨
      (o.pending = j ∧ o.exit = .reverted [] ∧ ChildGap f o))

theorem replay (dom : Domain mix) (snapshot : Snapshot mix oracle)
    (complete : Coverage.Complete rt router encode events ds groups)
    (supplied : Coverage.Supplied pre encode groups) (closed : Coverage.Closed pre encode ds)
    (gated : Gate.Screened rt) (native : World.Calls.precompile owner = false)
    (image : k.ledger.code owner = rt) (state : pre s (project k owner))
    (layout : ids.all (Coverage.sequenceEligible groups) = true)
    (sender : owner.val ≠ 0) (initial : mix.Ready owner k snapshot.book snapshot.ledger)
    (tested : allGas dom snapshot owner k s ds ids i = some r) :
    ReceiptsAt encode k i r := by
  unfold allGas at tested
  obtain ⟨index,_,ans⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨d,method,ans⟩ := Option.bind_eq_some_iff.mp ans
  obtain ⟨idx,mem,row⟩ := List.mem_filterMap.mp (List.mem_of_getElem? method)
  split at ans
  · contradiction
  next action =>
  obtain ⟨h,test⟩ := Option.filter_eq_some_iff.mp ans
  obtain ⟨direct,opened,pay,write,hit,allow,_⟩ := of_decide_eq_true test
  obtain ⟨p,_,target⟩ := Option.bind_eq_some_iff.mp h
  have writable : d.header.view = false := by simpa using action
  have mutable := write (by simp [writable])
  obtain ⟨code,normal,ready,rep,depth⟩ := directEntry (acts:=true) closed gated native image state
    direct opened (fun _ => mutable)
  have receipt := complete.sequenceReceipt supplied code normal (direct.1.trans direct.2.symm)
    rep (not_not_intro ready.free) row hit allow (List.all_eq_true.mp layout idx mem)
  have prepaid : mix.Ready i.frame.owner (i.credit k) snapshot.book snapshot.ledger := by
    rw [direct.2]
    exact ⟨creditReady initial.coins i,initial.apart,initial.other,initial.native,
      (congrFun (i.images k) mix.asset).trans initial.loaded,
      mix.stable _ _ _ initial.rep (congrFun (i.slots k) mix.asset)⟩
  have nz : i.frame.owner.val ≠ 0 := by rw [direct.2]; exact sender
  have path := p.proof
  simp only [ite_true] at path
  have chain := route prepaid mutable nz depth path target
  obtain ⟨o,ran,classified⟩ := chain.complete depth (receipt.receipt i.frame.gas)
  change World.Execution.run (i.credit k) i.frame = some o at ran
  refine ⟨o, by simp [ServiceReplay.driveJournal,pay,ran],?_⟩
  rcases classified with expected|⟨rolled,ex,gas⟩|⟨rolled,rev,gap⟩
  · have wire := predictedExit_of (encode:=encode) expected (fun h => h.2.1) (fun h => h.2.2.2)
    refine .inl ⟨?_,wire⟩
    cases r with
    | done => rw [show o.exit = .returned _ from wire.1];rfl
    | denied => rw [show o.exit = .reverted _ from wire.2];rfl
  · rcases receipt.exception ran ex with ro|low
    · exact Bool.false_ne_true (mutable.symm.trans ro) |>.elim
    · exact .inr (.inl ⟨rolled,ex,gas,low⟩)
  · exact .inr (.inr ⟨rolled,rev,gap⟩)

/-- Derive the eligible rows from authenticated coverage, including after ABI edits. -/
def indices (ds : List (Endpoint σ)) (groups : List (Coverage.Group σ)) :=
  (List.range ds.length).filter (Coverage.sequenceEligible groups)

/-- The reusable all-gas rule for this particular runtime and specification. -/
def Supported (rt : EVM.Bytes) (pre : σ → EVM.Storage.State → Prop) (encode : σ → List Nat)
    (ds : List (Endpoint σ)) (groups : List (Coverage.Group σ)) : Prop :=
  ∀ {Scope : Type} {peer : ReadPeer Scope} {mix : Mixed peer} {oracle : Oracle peer}
    (dom : Domain mix) (p : Snapshot mix oracle) {owner : World.Address} {k : State} {s : σ},
    World.Calls.precompile owner = false → k.ledger.code owner = rt → pre s (project k owner) →
    owner.val ≠ 0 → mix.Ready owner k p.book p.ledger → ∀ i r,
    allGas dom p owner k s ds (indices ds groups) i = some r → ReceiptsAt encode k i r

theorem supported (complete : Coverage.Complete rt router encode events ds groups)
    (supplied : Coverage.Supplied pre encode groups) (closed : Coverage.Closed pre encode ds)
    (gated : Gate.Screened rt) : Supported rt pre encode ds groups :=
  fun dom p _ _ _ native image state nz initial _ _ =>
    replay dom p complete supplied closed gated native image state
      (by simp [indices,List.all_eq_true]) nz initial
end Hence.IR.Auto.Batch.Timed.Calls.MoveForecast
