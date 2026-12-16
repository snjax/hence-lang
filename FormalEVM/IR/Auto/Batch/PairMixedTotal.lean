import FormalEVM.IR.Auto.Batch.PairInterleave

/-! Totality of a mixed history follows from the client's route table and
local execution of other root frames. Both successful and failed calls have
receipts. Only client frames consume the client's allowance scope. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed PairHistory

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat}
    {caller : World.Address} {j : State} {calls : List Invocation}
    {roles : List (List Header)} {codes : List Bytes} {targets : σ → List Nat}
    {a : σ} {live : LP.Scope}

theorem interleaveTotal
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (supplied : Remote.Supplies roles codes) (pins : Remote.pins j.ledger.code (targets a) codes = true)
    (native : World.Calls.precompile caller = false) (sep : LP.Separate live)
    (direct : ∀ i ∈ calls, i.frame.codeAt = i.frame.owner)
    (scope : ∀ i ∈ calls, i.frame.owner = caller → Covers ds r w live i.frame)
    (leaves : ∀ i ∈ calls, i.frame.owner ≠ caller →
      World.Calls.precompile i.frame.codeAt = false ∧
      World.Execution.Coverage.localOnly (j.ledger.code i.frame.codeAt) = true)
    (start : Linked caller j.ledger.code code (Ready live slots pairs safe) j a) :
    ∃ receipts final, series calls j = some (receipts,final) := by
  let same := fun z => targets z = targets a
  let link := fun t z => Linked caller j.ledger.code code (Ready live slots pairs safe) t z ∧ same z
  suffices ∃ receipts final b, series calls j = some (receipts,final) ∧
      Explains link (fun _ _ _ _ _ => True) calls j a receipts final b ∧ link final b by
    obtain ⟨receipts,final,_,ran,_⟩ := this
    exact ⟨receipts,final,ran⟩
  apply explainSeries (allowed := fun f => ∃ i ∈ calls, i.frame = f) _ _
    ⟨start,rfl⟩ (fun i hi => ⟨i,hi,rfl⟩)
  · exact fun ⟨h,pz⟩ _ => ⟨⟨⟨h.1.1,h.1.2.same rfl⟩,h.2.1,rfl⟩,pz⟩
  intro k z f entry allowed
  obtain ⟨h,pz⟩ := entry
  obtain ⟨i,mem,rfl⟩ := allowed
  by_cases owner : i.frame.owner = caller
  · let one : Invocation := {frame := i.frame}
    have covered : SupportedSeries caller code
        (fun z t => Ready live slots pairs safe z t ∧ same z) ds gs k.ledger.code [one] := by
      apply SupportedSeries.ofDependencies routes
      intro _ _ _ _ online _ req used
      rw [h.2.1]
      exact Remote.servesRouted supplied pins (online.2.2 ▸ used)
    obtain ⟨receipts,final,b,ran,_,post,stable⟩ := PairHistory.historyUnder
      (P := same) pz (fun h => (fixed.stable a).history h) cert
      (show Linked caller k.ledger.code code (Ready live slots pairs safe) k z from ⟨h.1,rfl,h.2.2⟩)
      native (by simpa using (show Direct caller one.frame from ⟨(direct i mem).trans owner,owner⟩))
      sep (by simpa using scope i mem owner) covered
    rw [series] at ran
    obtain ⟨o,exec,next⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj next
    exact ⟨o,b,exec,trivial,⟨post.1,post.2.1.trans h.2.1,post.2.2⟩,stable⟩
  obtain ⟨ordinary,leaf⟩ := leaves i mem owner
  have image := congrFun h.2.1 i.frame.codeAt
  obtain ⟨o,exec⟩ := World.Execution.Coverage.local_total leaf image ordinary
  have off := Remote.Between.unobserved exec (World.Execution.Coverage.local_quiet leaf image exec)
  have sameCode := Remote.keepImages h.2.1 exec
  have installed : o.pending.ledger.code caller = code := by rw [sameCode,← h.2.1]; exact h.1.1
  exact ⟨o,z,exec,trivial,⟨⟨installed,h.1.2.same (off.storage _ (Ne.symm owner))⟩,
    sameCode,off.free _ (Ne.symm owner) h.2.2⟩,pz⟩

end FormalEVM.IR.Auto.Batch.Asset
