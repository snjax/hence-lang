import FormalEVM.IR.Auto.Batch.PairMixedResults

/-! Run with lake env lean --trust=0 scripts/TestPairMixedResults.lean. -/
namespace TestPairMixedResults
open FormalEVM EVM World.Execution DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.Batch.Asset

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : IR.Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (IR.Auto.Coverage.Group σ)} {r w : List Nat} {P : FrameProof.Remote.EffectLaw}
    {d : Endpoint σ} {header : Header} {x y z : σ → Nat} {flow : Rule σ}
    {targets : σ → List Nat} {codes : List Bytes} {L R T : MixedProvider}
    {qs : List PairScope.Request} {roles : List (List Header)}

section Provider
variable {guarded : Bool} {book : σ → Nat → Nat} {base : Nat} (empty : σ)
    (c : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (localMethods : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (branch : PairHistory.LocalAt code
      (PairHistory.RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base)

example : MixedComplete (mixedProvider boot code ds r w base book safe) P :=
  mixedAudit empty c localMethods policy branch std layout

example (scope : PairScope.VisitScope ds r w qs) :
    MixedComplete (mixedScopedProvider boot code ds r w base book safe qs) P := by
  fail_if_success exact mixedAudit empty c localMethods policy branch std layout
  exact mixedScopedAudit empty c localMethods policy branch std layout scope

end Provider

variable (c : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routed : Routes roles targets ds)
    (services : FrameProof.Remote.Services P roles codes)
    (l : MixedComplete L P) (m : MixedComplete R P) (t : MixedComplete T P)
    (law : PairHistory.Flow ds slots pairs d header flow)

example {result : ResultRule σ}
    (select : ∀ calls, Selected targets codes (L.source calls) (R.source calls) x y)
    (derive : Consequence x y flow result) (scope : PairScope.Covered ds r w qs)
    (yx : Timed.Initially ctor (fun a => y a ≠ x a)) :
    Asset.MixedHistory boot code plan ctor slots ds r w targets codes P L R d x y flow result
      (.scoped qs) true :=
  Asset.mixedHistory (header := header) (domain := .scoped qs) (xy := true)
    c fixed routed services l m select law derive scope (fun req args a h => (yx req args a h).symm)

example {result : TripleRule σ}
    (select : ∀ calls, TripleSelected targets codes (L.source calls) (R.source calls) (T.source calls) x y z)
    (derive : TripleConsequence x y z flow result)
    (xy : Timed.Initially ctor (fun a => x a ≠ y a))
    (yz : Timed.Initially ctor (fun a => y a ≠ z a))
    (cs : PairCertificate boot code plan ctor slots pairs safe p events ds gs [] []) :
    Asset.MixedTripleHistory boot code plan ctor slots ds [] [] targets codes P L R T d x y z flow result
      .scalar true false true := by
  fail_if_success have wrong : Asset.Distinct ctor x z true := xy
  exact Asset.mixedTripleHistory (header := header) (domain := .scalar) (xy := true)
    (xz := false) (yz := true) cs fixed routed services l m t select law derive
    ⟨rfl,rfl⟩ xy True.intro yz

end TestPairMixedResults
