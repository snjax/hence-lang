import FormalEVM.IR.Auto.Batch.JournalABI
import FormalEVM.IR.Auto.Batch.LedgerMiss

/-! Admit malformed input to the same service history as successful calls.
    An excluded method can perform external calls. All remaining inputs
    must be covered by the catalog or an exact rejection certificate. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ProjectReplay
open ServiceReplay hiding Header
open DSL.Fixed (Header)

abbrev ExceptionSet := EVM.Input → Prop

def missed (excluded : ExceptionSet) (hs : List Header) (f : Frame) :=
  ¬ excluded (Pure.input f) ∧ ¬ allows hs f

def requestsExcept (roots : List Root) (token : Address) (excluded : ExceptionSet)
    [DecidablePred excluded] (a : Deployment) (xs : List Request) : Bool :=
  xs.all fun i => if i.frame.owner = token then
    i.frame.value == 0 && i.fee.isNone && i.frame.codeAt == i.frame.owner &&
      !decide (excluded (Pure.input i.frame))
    else requests roots a.client.target [i]

variable {roots : List Root} {token : Address} {image : Bytes} {tags : List Nat}
  {hs : List Header} {excluded : ExceptionSet} [DecidablePred excluded]

omit [DecidablePred excluded] in
theorem requestsExcept.permitted (registered : (⟨token,image,some tags⟩ : Root) ∈ roots)
    (mapped : hs.all (fun h => tags.contains (EVM.methodID h.canonical)) = true)
    (rejected : Leaf.Ledger.Rejects image (missed excluded hs)) :
    ∀ f : Frame, f.owner = token → f.codeAt = f.owner → ¬ excluded (Pure.input f) →
      ∃ r ∈ roots, r.permits f := by
  intro f owner same inside
  have addr := same.trans owner
  refine ⟨_,registered,addr,?_⟩
  by_cases hit : allows hs f
  · obtain ⟨h,m,matchH⟩ := hit
    simp only [Leaf.matchesHeader,decide_eq_true_eq] at matchH
    refine .inl ⟨addr,?_⟩
    change Region.sig (Pure.input f) ∈ tags
    rw [matchH.2.2.1]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp mapped h m)
  · right
    intro e gas s
    obtain ⟨cost,run⟩ := rejected _ ⟨inside,hit⟩ e s
    change (EVM.Storage.run image (Pure.input f) e gas s).1 ≠ .unsupported
    rw [run,Region.denied]
    split <;> simp

theorem requestsExcept.sound (registered : (⟨token,image,some tags⟩ : Root) ∈ roots)
    (mapped : hs.all (fun h => tags.contains (EVM.methodID h.canonical)) = true)
    (rejected : Leaf.Ledger.Rejects image (missed excluded hs)) :
    SoundInputs roots (requestsExcept roots token excluded) := by
  intro a xs ok i mem
  have row := List.all_eq_true.mp ok i mem
  split at row
  next owner =>
    simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,Bool.not_eq_true',decide_eq_false_iff_not] at row
    obtain ⟨⟨free,same⟩,inside⟩ := row
    exact ⟨free,same,.inr (requestsExcept.permitted registered mapped rejected _ owner same inside)⟩
  next => exact requests.sound row i (.head _)

theorem requestsExcept.direct {a : Deployment} {xs : List Request}
    (ok : requestsExcept roots token excluded a xs = true) :
    ∀ i ∈ xs, i.frame.owner = token → ¬ excluded (Pure.input i.frame) := by
  intro i mem owner
  have hit := List.all_eq_true.mp ok i mem
  simp [owner] at hit
  exact hit.2

theorem requestsExcept.admit (a : Deployment) (xs : List Request)
    (ok : requestsExcept roots token excluded a xs = true) :
    ∀ i ∈ xs, i.frame.owner = token →
      allows hs i.frame ∨ missed excluded hs i.frame := by
  intro i m owner
  by_cases hit : allows hs i.frame
  · exact .inl hit
  · exact .inr ⟨requestsExcept.direct ok i m owner,hit⟩

end FormalEVM.IR.Auto.Batch.JournalReplay
