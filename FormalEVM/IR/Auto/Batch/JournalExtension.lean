import FormalEVM.IR.Auto.Batch.JournalRoutes
import FormalEVM.IR.Auto.TextAudit

/-! Extend an automatically certified local service by a non-local entry.
    The extension proves its own call tree and its representation at return.
    Foreign roots and ordinary methods still use the original leaf checker.
    All three paths settle using the same receipt and the same keep flag. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ServiceReplay
attribute [local irreducible] World.Execution.run project

abbrev Extension (α : Type) := α → RecordedCall → α → Prop

inductive Extended {α : Type} (l : LeafSpec α) (accepts : ExceptionSet) (step : Extension α) :
    α → List RecordedCall → α → Prop
  | nil {s} : Extended l accepts step s [] s
  | ordinary {q : RecordedCall} {qs s u t}
      (outside : q.frame.owner = l.target → ¬ accepts (Pure.input q.frame))
      (one : Sequence l s [q] u)
      (tree : Watched l.inspect q.entry (start q.entry q.frame) q.receipt)
      (tail : Extended l accepts step u qs t) : Extended l accepts step s (q :: qs) t
  | extension {q : RecordedCall} {qs s u t}
      (own : q.frame.owner = l.target) (image : q.frame.codeAt = l.target)
      (admitted : accepts (Pure.input q.frame))
      (entry : l.ready q.entry s) (post : step s q u) (pending : l.ready q.receipt.pending u)
      (tail : Extended l accepts step (if q.keep && q.receipt.exit.success then u else s) qs t) :
      Extended l accepts step s (q :: qs) t

variable {α : Type} {l : LeafSpec α} {accepts : ExceptionSet} {step : Extension α}

def Extends (l : LeafSpec α) (accepts : ExceptionSet) (step : Extension α) :=
  ∀ ⦃s j f o⦄, ∀ keep : Bool, l.ready j s → f.owner = l.target → f.codeAt = l.target →
    accepts (Pure.input f) → World.Execution.run j f = some o →
      ∃ u, step s ⟨j,f,o,keep⟩ u ∧ l.ready o.pending u

set_option maxHeartbeats 500000 in
theorem Extends.link {j k : State} {xs : List Request} {qs : List RecordedCall} {s : α}
    (rule : Extends l accepts step)
    (permit : ∀ u f, l.permit u f)
    (initial : l.ready j s)
    (played : driveJournal j xs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner)
    (localEntry : ∀ q ∈ qs, q.frame.owner = l.target → ¬ accepts (Pure.input q.frame) → l.accepts q.frame)
    (externalEntry : ∀ q ∈ qs, q.frame.owner ≠ l.target → l.acceptsAll q.receipt.observed) :
    ∃ t, Extended l accepts step s qs t ∧ l.ready k t := by
  induction xs generalizing j qs s with
  | nil =>
    cases Option.some.inj played
    exact ⟨s,.nil,initial⟩
  | cons i rest ih =>
    rw [driveJournal] at played
    split at played
    · contradiction
    rename_i funds
    obtain ⟨o,ran,more⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨rs,z⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    have next := fun {u} (h : l.ready (i.settle j o) u) =>
      ih h tail (fun q m => direct q (.tail _ m))
        (fun q m => localEntry q (.tail _ m)) (fun q m => externalEntry q (.tail _ m))
    by_cases own : i.frame.owner = l.target
    · have code := (direct _ (.head _)).trans own
      have entry := l.transport initial (congrFun (i.images j) _) (congrFun (i.slots j) _)
      have opened := l.transport initial (congrFun (i.opened j).1 _) (congrFun (i.opened j).2 _)
      by_cases hit : accepts (Pure.input i.frame)
      · obtain ⟨u,post,pending⟩ := rule i.keep entry own code hit ran
        obtain ⟨t,seq,last⟩ := next (i.leafReady j o (l := l) opened pending)
        exact ⟨t,.extension own code hit entry post pending seq,last⟩
      obtain ⟨exec,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
      obtain ⟨quiet,u,post,pending⟩ :=
        l.certify entry own code (localEntry _ (.head _) own hit) (permit _ _) exec
      obtain ⟨t,seq,last⟩ := next (i.leafReady j o (l := l) opened pending)
      exact ⟨t,.ordinary (fun _ => hit)
        (.cons entry (fun _ => ⟨code,post,quiet⟩) (fun h => (h own).elim) pending .nil)
        (Gate.noCalls tree quiet) seq,last⟩
    · have one : driveJournal j [i] = some ([i.record j o],i.settle j o) := by
        simp only [driveJournal, funds,ite_false,ran,bind,Option.bind,pure,Pure.pure]
      obtain ⟨watch,u,seq,settled⟩ := ServiceReplay.link l initial one
        (by rintro _ m e; cases List.mem_singleton.mp m; exact (own e).elim)
        (by rintro _ m; cases List.mem_singleton.mp m; exact externalEntry _ (.head _) own) permit
      obtain ⟨t,more,last⟩ := next settled
      exact ⟨t,.ordinary (fun h => (own h).elim) seq (watch _ (.head _)) more,last⟩

variable {scope : Type} {p : Dynamic.TextSource scope}

def Authored (p : Dynamic.TextSource scope) : Extension DSL.State := fun s q u =>
  p.Audit s q.entry q.frame q.receipt ∧ TextStep p q s u

theorem authored {c : Leaf.Catalog Unit} {token : Address}
    {layout : Dynamic.TextLayout} {price fee : Nat} {meter : Writer.Meter}
    {miss : Frame → Prop} (reject : Leaf.Ledger.Rejects c.profile.code miss)
    (live : scope)
    (repr : ∀ a st, c.profile.repr () a st ↔ p.valid a ∧ p.rep live st a)
    (cert : p.Complete layout c.profile.code accepts price fee meter) :
    Extends (Leaf.Ledger.peerWithMiss c token () reject) accepts (Authored p) := by
  intro s j f o keep entry own code hit ran
  change f.owner = token at own
  change f.codeAt = token at code
  change (c.peer token ()).ready j s at entry
  obtain ⟨u,post,pending⟩ := writeStep live repr cert.success keep entry own code hit ran
  obtain ⟨valid,rep⟩ := (repr s _).mp entry.2.2
  exact ⟨u,⟨cert.audit valid (own ▸ rep) (code ▸ entry.1) (code ▸ entry.2.1) hit ran,post⟩,pending⟩

end FormalEVM.IR.Auto.Batch.JournalReplay
