import Hence.IR.Auto.Batch.ReadShortfall
import Hence.IR.Auto.Progress

/-! Classify a freshly opened journal request using a projected read path.
The checker infers the schedule directly from the DSL without a price table. -/
namespace Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
open World.Execution DSL.Fixed FrameProof JournalReplay.Participants
attribute [local irreducible] World.Execution.run
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {σ : Type} {owner : World.Address} {k : State} {s : σ}
  {ds : List (Endpoint σ)} {ids : List Nat}
  {i : ServiceReplay.Request} {r : Disposition σ} {Q : ServiceReplay.Request → Path σ}
  {pre : σ → EVM.Storage.State → Prop} {encode : σ → List Nat}
  {rt : EVM.Bytes} {router : Bucket.Plan} {groups : List (Coverage.Group σ)} {events : List Event}
  {rate : Header → Nat}

/-- An existential schedule costs nothing at runtime. Only the chosen
branch of each continuation is traversed. -/
structure Target (P : Path σ) (prog : Flow (Result σ)) where
  out : Disposition σ
  proof : ∃ hs, P out prog hs

def follow {P : Path σ} (reader : Reader P) : (prog : Flow (Result σ)) → Option (Target P prog)
  | .done r => some ⟨.done r, [], reader.done⟩
  | .fail => some ⟨.denied [], [],reader.fail⟩
  | .reason _ => none
  | .call q k => do
    guard (q.method.accepts q.args)
    if viewing : q.method.view = true then
      match ← reader.read q viewing with
      | .refused ok => return ⟨.denied [],q.method::[],ok⟩
      | .word n ok =>
        let tail ← follow reader (k (.returned [n]))
        return ⟨tail.out,by
          obtain ⟨hs,path⟩ := tail.proof
          exact ⟨q.method :: hs,ok path⟩⟩
    else none

/-- Retain the ABI, solvency and entry checks even for zero gas. The returned
disposition is the DSL target, not a prediction that the budget suffices. -/
def allGas (reader : ∀ i, Reader (Q i)) (owner : World.Address) (k : State) (s : σ)
    (ds : List (Endpoint σ)) (ids : List Nat) (i : ServiceReplay.Request) := do
  let tag := Region.sig (World.Pure.input i.frame)
  let rows := pick ds ids
  let index ← rows.findIdx? (fun d : Endpoint σ => tag == FixedEntry.tag d.header)
  let d ← rows[index]?
  NextResolved.check owner k d (fun _ => 0) i
    ((follow (reader i) (strict (Remote.program d s (i.credit k) i.frame))).map Target.out)

/-- The journal settles a normal DSL outcome, a parent shortfall with its
tariff witness or an empty revert following a demonstrably underfunded child. -/
def ReceiptsAt (encode : σ → List Nat) (rate : Header → Nat) (k : State) (i : ServiceReplay.Request) (r : Disposition σ) :=
  let j := i.credit k
  let f := i.frame
  ∃ o, ServiceReplay.driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
    ((o.exit.success = r.success ∧ PredictedExit encode f.owner j r o) ∨
       (o.pending = j ∧ o.exit = .exception ∧ o.gasLeft = 0 ∧
         ∃ held, Remote.Short j f held (fun gas => World.Execution.run j {f with gas}) f.gas) ∨
       (o.pending = j ∧ o.exit = .reverted [] ∧ ∃ held, ChildGap rate j f held o))

theorem replay (reader : ∀ i, Reader (Q i)) (complete : Coverage.Complete rt router encode events ds groups)
    (supplied : Coverage.Supplied pre encode groups) (closed : Coverage.Closed pre encode ds)
    (gated : Gate.Screened rt) (native : World.Calls.precompile owner = false)
    (image : k.ledger.code owner = rt) (state : pre s (project k owner))
    (layout : ids.all (Coverage.remoteEligible groups) = true)
    (serve : ∀ i : ServiceReplay.Request, Coverage.Direct owner i.frame →
        (i.credit k).depth + 1 ≤ 1024 → ∀ {r prog hs}, Q i r (strict prog) hs →
          Route rate (i.credit k) i.frame r prog)
    (checked : allGas reader owner k s ds ids i = some r) :
    ReceiptsAt encode rate k i r := by
  unfold allGas at checked
  obtain ⟨index,_,ans⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨d,method,ans⟩ := Option.bind_eq_some_iff.mp ans
  obtain ⟨idx,mem,row⟩ := List.mem_filterMap.mp (List.mem_of_getElem? method)
  obtain ⟨h,test⟩ := Option.filter_eq_some_iff.mp ans
  obtain ⟨direct,opened,pay,write,hit,allow,_⟩ := of_decide_eq_true test
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨code,normal,ready,rep,depth⟩ := directEntry closed gated native image state direct opened write
  have receipt := complete.remoteReceipt supplied code normal (direct.1.trans direct.2.symm)
    rep (not_not_intro ready.free) row hit allow (List.all_eq_true.mp layout idx mem)
  obtain ⟨hs,path⟩ := p.proof
  obtain ⟨o,ran,classified⟩ := (serve i direct depth path).complete depth (receipt.receipt i.frame.gas)
  change World.Execution.run (i.credit k) i.frame = some o at ran
  refine ⟨o, by simp [ServiceReplay.driveJournal,pay,ran],?_⟩
  rcases classified with expected|⟨rolled,ex,gas⟩|⟨rolled,rev,gap⟩
  · have wire := predictedExit_of (encode:=encode) expected (fun h => h.2.1) (fun h => h.2.2.2.2)
    refine .inl ⟨?_,wire⟩
    generalize p.out = r at wire ⊢
    cases r with
    | done => rw [show o.exit = .returned _ from wire.1];rfl
    | denied => rw [show o.exit = .reverted _ from wire.2];rfl
  · rcases receipt.exception ran ex with ⟨held,ro⟩|low
    · exact Bool.false_ne_true ((write held).symm.trans ro) |>.elim
    · exact .inr (.inl ⟨rolled,ex,gas,_,low⟩)
  · exact .inr (.inr ⟨rolled,rev,_,gap⟩)

/-- The reusable all-gas rule for this particular runtime and specification. -/
def Supported (rt : EVM.Bytes) (pre : σ → EVM.Storage.State → Prop) (encode : σ → List Nat)
    (ds : List (Endpoint σ)) (groups : List (Coverage.Group σ)) : Prop :=
  ∀ {Q : ServiceReplay.Request → Path σ} {rate : Header → Nat} (reader : ∀ i, Reader (Q i))
    {owner : World.Address} {k : State} {s : σ} {ids : List Nat},
    World.Calls.precompile owner = false → k.ledger.code owner = rt → pre s (project k owner) →
    ids.all (Coverage.remoteEligible groups) = true →
    (∀ i : ServiceReplay.Request, Coverage.Direct owner i.frame →
        (i.credit k).depth + 1 ≤ 1024 → ∀ {r prog hs}, Q i r (strict prog) hs →
          Route rate (i.credit k) i.frame r prog) → ∀ i r,
    allGas reader owner k s ds ids i = some r → ReceiptsAt encode rate k i r

theorem supported (complete : Coverage.Complete rt router encode events ds groups)
    (supplied : Coverage.Supplied pre encode groups) (closed : Coverage.Closed pre encode ds)
    (gated : Gate.Screened rt) : Supported rt pre encode ds groups :=
  fun reader _ _ _ _ native image state layout serve _ _ =>
    replay reader complete supplied closed gated native image state layout serve
end Hence.IR.Auto.Batch.Timed.Calls.ReadForecast
