import Hence.IR.Auto.Batch.MoveBudgets
import Hence.IR.Auto.Batch.MoveAdmission
import Hence.IR.Auto.Batch.MoveCoinTotal
import Hence.ThreePool.MoveShares
import Hence.ThreePool.MovePolicy

/-! Predict any supported mutable path from the books of each checked prefix.
The runtime and DSL determine the rows. No minimum gas or price table is needed. -/
namespace Hence.ThreePool.MoveForecast
open IR.Auto IR.Auto.Batch FrameProof DSL.ThreePool ProjectReplay JournalReplay Participants
open Timed.Calls.MoveForecast (Snapshot allGas ReceiptsAt)
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def targetMoves {live : LP.Scope} {token : World.Address} {books : List Book} {who : List Nat}
    (s : Snapshot (roles live token books who) shares) (owner : World.Address)
    (k : World.Execution.State) (a : Pool) (i : ServiceReplay.Request) :
    Option (Timed.Calls.Disposition Pool) := do
  let dom ← domain live token books who
  allGas dom s owner k a methods (Timed.Calls.MoveForecast.indices methods groups) i

def mutableRows := Timed.Calls.MoveForecast.indices methods groups

theorem covered :
    (mutableRows ⊆ MovePolicy.rows ∧ MovePolicy.rows ⊆ mutableRows) ∧
    (pick methods mutableRows).all (fun x => !x.header.view) = true := by decide +kernel

private theorem pick_mono {α : Type} (xs : List α) {l r : List Nat}
    (inc : l ⊆ r) : pick xs l ⊆ pick xs r := by
  intro x mem
  obtain ⟨idx,h,e⟩ := List.mem_filterMap.mp mem
  exact List.mem_filterMap.mpr ⟨idx,inc h,e⟩

private theorem pairIn {a b : Nat} {xs : List Nat} (x : a ∈ xs) (y : b ∈ xs) :
    [a,b] ⊆ xs := by simp [List.cons_subset,x,y]

theorem resolveMoves {owner token : World.Address} {who : List Nat} {books : List Book}
    {k : World.Execution.State} {s : Pool} {live : LP.Scope} {d : DSL.Fixed.Endpoint Pool}
    {i : ServiceReplay.Request} (p : Snapshot (roles live token books who) shares)
    (start : (roles live token books who).Ready owner k p.book p.ledger)
    (pins : peerAddresses s = token.val :: books.map (·.token.val))
    (domainOK : ready who books = true)
    (tracked : owner.val ∈ who) (caller : i.frame.sender.val ∈ who)
    (mem : d ∈ pick methods mutableRows)
    (admitted : NextResolved.envelope owner k d i 0) :
    ∃ r, targetMoves p owner k s i = some r := by
  have sep : TokenPeers.separate (AddressBook.cells who) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp domainOK).1).2
  obtain ⟨cfg,ok⟩ : ∃ cfg, domain live token books who = some cfg := by
    unfold domain
    rw [dite_eq_left sep]
    exact ⟨_,rfl⟩
  have writable : d.header.view = false := by simpa using List.all_eq_true.mp covered.2 d mem
  have listed := pick_mono methods covered.1.1 mem
  have available : ∀ q, MovePolicy.policy s (Surface.message (i.credit k) i.frame) q →
      q.method.accepts q.args = true →
      Timed.Calls.MoveForecast.Available cfg true i.frame.owner shares q := by
    rintro q (⟨addr,head⟩|⟨hit,called,args⟩) valid
    · exact shares_available (addr.trans (List.cons.inj pins).1) head valid
    · rw [(List.cons.inj pins).2] at hit
      obtain ⟨b,mb,eq⟩ := List.mem_map.mp hit
      have other : q.target ≠ token.val := fun h => start.apart ⟨b,mb,Fin.ext (eq.trans h).symm⟩
      have own : i.frame.owner.val ∈ who := by rw [admitted.1.2]; exact tracked
      refine Timed.Calls.MoveForecast.Available.coinOfParticipants (who:=who) valid other
        ⟨b.token,eq.symm,b,mb,rfl⟩ called rfl own ?_
      exact List.Subset.trans args (pairIn own caller)
  obtain ⟨r,hit⟩ := Timed.Calls.MoveForecast.allGas_total (s := s) cfg p complete mem
    admitted writable (MovePolicy.allMoves d listed) available
  refine ⟨r,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨cfg,ok,hit⟩

/-- For admitted requests, a missing prediction is a proof failure.
    The replay obligation also applies to every other returned prediction. -/
structure Budgets (who : List Nat) (owner : World.Address) (k : World.Execution.State)
    (target : ServiceReplay.Request → Option (Timed.Calls.Disposition Pool)) : Prop where
  total : owner.val ∈ who → ∀ d ∈ pick methods mutableRows, ∀ i, i.frame.sender.val ∈ who →
    NextResolved.envelope owner k d i 0 → ∃ r, target i = some r
  replay : ∀ i r, target i = some r → ReceiptsAt storage k i r

def After (peers : Images) (txs : List Transaction) (roots : List Root)
    (token : World.Address) (books : List Book) (requests : List ServiceReplay.Request)
    (initial : DSL.State) :=
    PrefixResult ThreePool.init code storage Ready peers txs roots token books requests
      fun who qs owner k s =>
        ∃ (dom : Leaf.Ledger.Domain) (p : Snapshot (roles dom.live token books who) shares),
          dom.keys = AddressBook.pairs who ∧ AccountsAt who books qs p.book ∧
          Extended (Leaf.Ledger.peerWithMiss (CurveLP.External.withKeys dom) token ()
            CurveLP.External.rejection) (CurveLP.Accepts .set_name) (Authored CurveLP.textSource)
            initial qs p.ledger ∧
          (roles dom.live token books who).Ready owner k p.book p.ledger ∧
          Budgets who owner k (targetMoves p owner k s)

theorem everyBudget {token : World.Address} {initial : DSL.State}
    {peers : Images} {txs : List Transaction} {roots : List Root}
    {books : List Book} {requests : List ServiceReplay.Request}
    {targets : Pool → List Nat} {codes : List EVM.Bytes} {accounted : Accounting}
    (active : FromActivation ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready targets codes accounted peers txs)
    (past : Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan methods groups Ready peers txs roots token books CurveLP.External.withKeys initial
      CurveLP.textSource (CurveLP.Accepts .set_name) (fun _ => CurveLP.External.rejection) requests)
    (origins : seeds ((ThreePool.init,code)::peers) txs books = true)
    (apart : MoveFrames.separated peers txs token books = true) :
    After peers txs roots token books requests initial := by
  refine MoveFrames.withBooks active past origins apart ?_
  intro who qs owner k s book dom ledger domainOK native image state nz pinned paths keys path start
  refine ⟨dom,snapshot start,keys,paths,path,start,⟨?_,?_⟩⟩
  · intro tracked d mem i caller admitted
    exact resolveMoves (snapshot start) start pinned domainOK tracked caller mem admitted
  intro i r hit
  obtain ⟨cfg,_,ok⟩ := Option.bind_eq_some_iff.mp hit
  exact Timed.Calls.MoveForecast.supported complete Ready.supplied Ready.closed installed.screened
    cfg (snapshot start) native image state nz start i r ok

end Hence.ThreePool.MoveForecast
