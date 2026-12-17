import FormalEVM.IR.Auto.Batch.LedgerClosure
import FormalEVM.IR.Auto.Batch.JournalReplay

/-! A wire rejection is a visit. Keep the exact receipt and the opening
model in the same linked history as the surrounding successful calls. -/
namespace FormalEVM.IR.Auto.Batch.Leaf.Ledger
open World World.Execution ServiceReplay JournalReplay

/-- Storage-machine evidence is independent of any validity invariant or
source state. In particular there is no assumption on the caller's gas. -/
def Rejects (image : Bytes) (miss : Frame → Prop) : Prop :=
  ∀ f, miss f → ∀ e s, ∃ cost, ∀ gas,
    EVM.Storage.run image (Pure.input f) e gas s = Region.denied s cost gas

/-- The same cost witnesses the instruction path and the charged receipt,
including when the supplied gas does not reach REVERT. -/
def Rejected (image : Bytes) (j : State) (f : Frame) (o : Outcome) : Prop :=
  ∃ cost, (∀ gas, EVM.Storage.run image (Pure.input f) (World.Execution.context j f) gas
    (project j f.owner) = Region.denied (project j f.owner) cost gas) ∧
    o = Pure.expected ⟨cost,true,[]⟩ j f.gas

variable {image : Bytes} {miss : Frame → Prop} {j k : State} {f : Frame} {o : Outcome}

theorem Rejects.result (proof : Rejects image miss) (outside : miss f)
    (native : Calls.precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = image)
    (actual : Executed j f o) : Rejected image j f o := by
  subst image
  obtain ⟨cost,bill⟩ := proof f outside (World.Execution.context j f) (project j f.owner)
  refine ⟨cost,bill,actual.eq_of_run (of_storage native (bill f.gas) ?_).1⟩
  unfold Region.denied Pure.expected
  split <;> simp [observe,Pure.observed,patch_project]

theorem Rejected.rollback (h : Rejected image j f o) :
    o.observed = [] ∧ o.pending = j ∧ o.exit.success = false := by
  obtain ⟨_,_,rfl⟩ := h
  unfold Pure.expected
  split <;> exact ⟨rfl,rfl,rfl⟩

/-- Add a proved rejection branch to an arbitrary installed leaf. Keep
the original permit policy and carry all states across the same visits. -/
def withMiss {α : Type} (l : LeafSpec α)
    (installed : ∀ {j s}, l.ready j s →
      Calls.precompile l.target = false ∧ j.ledger.code l.target = image)
    (proof : Rejects image miss) : LeafSpec α where
  target := l.target
  accepts f := l.accepts f ∨ miss f
  permit := l.permit
  ready := l.ready
  post j f o s t := l.post j f o s t ∨ (miss f ∧ Rejected image j f o ∧ t = s)
  transport := l.transport
  certify := by
    intro j f o s ready own code hit permit ran
    rcases hit with yes | no
    · obtain ⟨quiet,t,step,post⟩ := l.certify ready own code yes permit ran
      exact ⟨quiet,t,.inl step,post⟩
    · obtain ⟨native,loaded⟩ := installed ready
      have failed := proof.result no (code ▸ native) (code ▸ loaded) ran
      exact ⟨failed.rollback.1,s,.inr ⟨no,failed,rfl⟩,failed.rollback.2.1.symm ▸ ready⟩

variable {Scope : Type} {c : Catalog Scope} {token : Address} {live : Scope}
    {d : Domain} {hs : List DSL.Fixed.Header} {s : DSL.State}
    {xs : List Request} {qs : List RecordedCall}

/-- A valid header cannot take the rejection branch, even with a missing
key, a disabled permission or an overbroad miss predicate. -/
def peerWithMiss (c : Catalog Scope) (token : Address) (live : Scope)
    (rejection : Rejects c.profile.code miss) : LeafSpec DSL.State :=
  withMiss (miss := fun f => miss f ∧ ¬ ∃ h ∈ c.entries, matchesHeader h f = true)
    (c.peer token live) (fun r => ⟨r.1,r.2.1⟩) (fun f m => rejection f m.1)

theorem linkWithMiss (rejection : Rejects c.profile.code miss)
    (initial : (c.peer token live).ready j s)
    (played : driveJournal j xs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner)
    (valid : validHeaders hs = true) (entries : c.entries = hs) (filter : c.permit = d.permit)
    (keys : d.keys = collect token (visits qs))
    (hits : ∀ f ∈ visits qs, f.owner = token → (∃ h ∈ hs, matchesHeader h f = true) ∨ miss f) :
    ServiceReplay.Linked (peerWithMiss c token live rejection) s qs k := by
  subst hs
  have visit (f : Frame) (mem : f ∈ visits qs) (own : f.owner = token) :
      (peerWithMiss c token live rejection).accepts f := by
    by_cases ok : ∃ h ∈ c.entries, matchesHeader h f = true
    · obtain ⟨h,row,hit⟩ := ok
      left
      refine List.any_eq_true.mpr ⟨h,row,Bool.and_eq_true_iff.mpr ⟨hit,?_⟩⟩
      rw [filter]
      exact Domain.permit_of_collect keys (List.all_eq_true.mp valid h row) hit mem own
    · exact .inr ⟨(hits f mem own).resolve_left ok,ok⟩
  refine ServiceReplay.link _ initial played ?_ ?_
  · exact fun q mem own =>
      ⟨(direct q mem).trans own,visit _ (List.mem_flatMap.mpr ⟨q,mem,.head _⟩) own⟩
  · exact fun q mem o reached =>
      visit _ (List.mem_flatMap.mpr ⟨q,mem,.tail _ (List.mem_map.mpr ⟨o,reached,rfl⟩)⟩)

end FormalEVM.IR.Auto.Batch.Leaf.Ledger
