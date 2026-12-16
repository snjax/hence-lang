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

-- Only the provider with the supply law needs the additional getter check.
example (total : SupplyReceipt book safe ds slots pairs events) :
    MixedCheckedStock (mixedProvider boot code ds r w base book safe) P := by
  fail_if_success exact mixedAudit empty c localMethods policy branch std layout
  exact mixedCheckStock empty c localMethods policy branch std layout total

example (scope : PairScope.VisitScope ds r w qs)
    (total : SupplyReceipt book safe ds slots pairs events) :
    MixedCheckedStock (mixedScopedProvider boot code ds r w base book safe qs) P := by
  fail_if_success exact mixedCheckStock empty c localMethods policy branch std layout total
  exact mixedScopedCheckStock empty c localMethods policy branch std layout scope total

end Provider

-- A direct call advances the opening of the subsequent pool step, but
-- has no child calls and therefore requires no balance or supply replies.
example {images base} {j : State} {direct pool : Outcome} {vs : List Timed.Calls.Visit}
    (ledger : Stock images code base direct.pending [pool] [vs]) :
    Stock images code base j [direct,pool] [[],vs] := by
  fail_if_success have wrong : Stock images code base j [direct,pool] [vs,vs] := Stock.skip ledger
  exact Stock.skip ledger

-- The stock check at the pool step must refer to the state after the
-- preceding direct call, even when both frames share the transaction.
example {images base} {j : State} {direct pool : Outcome} {vs : List Timed.Calls.Visit}
    (ledger : Stock images code base j [direct,pool] [[],vs])
    (token owner : World.Address) (n tail) (installed : images token = code)
    (reads : vs.map Timed.Calls.Visit.entryValue = Counted token owner.val n tail) :
    SoleHolder base direct.pending token owner.val n := by
  cases ledger with
  | cons _ next =>
    cases next with
    | cons held _ => exact held token installed owner n tail reads

variable (c : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routed : Routes roles targets ds)
    (supplied : FrameProof.Remote.Supplies roles codes) (services : FrameProof.Remote.Services P roles codes)
    (l : MixedComplete L P) (m : MixedComplete R P) (t : MixedComplete T P)
    (law : PairHistory.Flow ds slots pairs d header flow)

example {result : ResultRule σ}
    (select : ∀ calls, Selected targets codes (L.source calls) (R.source calls) x y)
    (derive : Consequence x y flow result) (scope : PairScope.Covered ds r w qs)
    (yx : Timed.Initially ctor (fun a => y a ≠ x a)) :
    Asset.MixedHistory boot code plan ctor slots ds r w targets codes P L R d x y flow result
      (.scoped qs) true :=
  Asset.mixedHistory (header := header) (domain := .scoped qs) (xy := true)
    c fixed routed supplied services l m select law derive scope (fun req args a h => (yx req args a h).symm)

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
    (xz := false) (yz := true) cs fixed routed supplied services l m t select law derive
    ⟨rfl,rfl⟩ xy True.intro yz

-- A pool request, a direct token call and another pool request. The caller
-- supplies no execution witness. The token key need not belong to the pool scope.
example {caller : World.Address} {j : State} {live : LP.Scope} {a : σ}
    (first token last : Invocation)
    (pins : FrameProof.Remote.pins j.ledger.code (targets a) codes = true)
    (ordinary : World.Calls.precompile caller = false) (sep : LP.Separate live)
    (direct : ∀ i ∈ [first,token,last], i.frame.codeAt = i.frame.owner)
    (one : first.frame.owner = caller) (other : token.frame.owner ≠ caller)
    (two : last.frame.owner = caller)
    (left : PairHistory.Covers ds r w live first.frame) (right : PairHistory.Covers ds r w live last.frame)
    (native : World.Calls.precompile token.frame.codeAt = false)
    (leaf : World.Execution.Coverage.localOnly (j.ledger.code token.frame.codeAt) = true)
    (start : PairHistory.Linked caller j.ledger.code code (PairHistory.Ready live slots pairs safe) j a) :
    ∃ receipts final, series [first,token,last] j = some (receipts,final) := by
  refine interleaveTotal c fixed routed supplied pins ordinary sep direct ?_ ?_ start
  · intro i mem same
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact left
    · contradiction
    · exact right
  intro i mem away
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · contradiction
  · exact ⟨native,leaf⟩
  · contradiction

end TestPairMixedResults
