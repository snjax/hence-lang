import FormalEVM.IR.Auto.Batch.PairResults
import FormalEVM.IR.Auto.Batch.PairVisitScope

/-! Keep the entire checked allowance domain, including cells touched only
by direct calls to the provider before the client was activated. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory

variable {σ : Type} {ds : List (Endpoint σ)} {r w : List Nat} {qs : List PairScope.Request}
  {chunks : List (List Calls.Visit)} {x : World.Address}

/-- Appending visits inside a declared domain does not change its scope. -/
theorem selectedScope (selected : PairScope.Selected ds r w qs chunks x) :
    let extra := fun (_ : World.Address) => PairScope.collect ds r w (qs.map PairScope.probe)
    PairScope.scope (visitedKeys ds r w chunks extra x) = PairScope.scope (extra x) := by
  intro extra
  funext a b
  apply propext
  refine ⟨fun mem => ?_,fun mem => List.mem_append_left _ mem⟩
  rcases List.mem_append.mp mem with prior | visits
  · exact prior
  obtain ⟨vs,hv,seen⟩ := List.mem_flatMap.mp visits
  obtain ⟨v,mem,used⟩ := List.mem_flatMap.mp seen
  split at used
  · rename_i own
    exact selected vs hv v mem own used
  contradiction

def scopedProvider (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (base : Nat) (qs : List PairScope.Request) : Source :=
  ⟨code,base,fun caller j chunks =>
    ∀ x, reached chunks x → j.ledger.code x = code →
      PairScope.Selected ds r w qs chunks x ∧
      Origin boot ds r w caller j x (PairScope.scope (PairScope.collect ds r w (qs.map PairScope.probe)))⟩

theorem scopedOrigin {boot code : Bytes} {base : Nat} {caller : World.Address} {j : State}
    (checked : PairScope.VisitScope ds r w qs)
    (setup : (scopedProvider boot code ds r w base qs).setup caller j chunks) :
    ProvenanceWith (fun _ => PairScope.collect ds r w (qs.map PairScope.probe))
      boot code ds r w caller j chunks := by
  constructor
  · intro x image
    apply (checked chunks x _).1
    intro vs hv v mem own
    exact (setup x ⟨vs,hv,v,mem,own⟩ image).1 vs hv v mem own
  · intro x seen image
    obtain ⟨selected,origin⟩ := setup x seen image
    rw [← selectedScope selected] at origin
    exact origin

theorem scopedAudit {guarded : Bool} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {gs : List (Group σ)} {P : Remote.EffectLaw}
    {book : σ → Nat → Nat} {base : Nat}
    (layout : Physical book slots base)
    (netted : Matches book guarded code slots pairs p events ds gs r w P)
    (history : if guarded then FromHistory boot code plan ctor slots pairs safe p events ds gs r w P
        else FromActivation boot code plan ctor slots pairs safe p events ds gs r w P)
    (checked : PairScope.VisitScope ds r w qs) :
    Complete (scopedProvider boot code ds r w base qs) P := by
  intro caller calls receipts final chunks runtime s peers op j path setup
  let extra := fun (_ : World.Address) => PairScope.collect ds r w (qs.map PairScope.probe)
  apply auditWith extra layout netted history runtime s peers op path
  exact scopedOrigin checked setup

end FormalEVM.IR.Auto.Batch.Asset
