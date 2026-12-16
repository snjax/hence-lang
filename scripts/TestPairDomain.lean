import FormalEVM.IR.Auto.Batch.PairTriple

/-! Run with lake env lean --trust=0 scripts/TestPairDomain.lean. -/
namespace TestPairDomain
open FormalEVM EVM World.Execution DSL.Fixed IR.Auto IR.Auto.Batch IR.Auto.Batch.Asset

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : IR.Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Coverage.Group σ)} {r w : List Nat} {P : FrameProof.Remote.EffectLaw}
    {d : Endpoint σ} {header : Header} {x y z : σ → Nat} {flow : Rule σ}
    {targets : σ → List Nat} {codes : List Bytes} {L R T : Asset.Source}
    {qs : List PairScope.Request} {calls : List Invocation}

-- A scoped link covers arbitrary histories on the same keys.
example (ok : PairScope.Covered ds r w qs)
    (within : ∀ i ∈ calls, PairScope.Within ds r w qs i.frame) :
    Domain.manual.Allows ds r w calls :=
  Domain.Valid.cover (domain := .scoped qs) ok within

-- Neither a read-only nor a write-only table can use scalar mode.
example : Domain.scalar.Allows ds [] [] calls := by
  fail_if_success have wrong : Domain.scalar.Valid ds [1] [] := ⟨rfl,rfl⟩
  fail_if_success have wrong : Domain.scalar.Valid ds [] [2] := ⟨rfl,rfl⟩
  exact True.intro

example (i : Invocation) (outside : ¬PairScope.Within ds r w qs i.frame) :
    ¬(Domain.scoped qs).Allows ds r w [i] :=
  fun inside => outside (inside i List.mem_cons_self)

-- Exercise exactly the positional arguments used by the linker.
variable (c : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (services : PairHistory.WithServices boot code plan ctor slots pairs safe p events ds gs
      r w targets codes P)
    (l : Complete L P) (m : Complete R P) (t : Complete T P)
    (law : PairHistory.Flow ds slots pairs d header flow)

example {result : ResultRule σ} (select : Selected targets codes L R x y)
    (derive : Consequence x y flow result) (scope : PairScope.Covered ds r w qs)
    (yx : Timed.Initially ctor (fun a => y a ≠ x a)) :
    Asset.History boot code plan ctor slots ds r w targets codes P L R d x y flow result
      (.scoped qs) true :=
  Asset.history (header := header) (domain := .scoped qs) (xy := true)
    c services l m select law derive scope
    (fun req args a h => (yx req args a h).symm)

example {result : ResultRule σ} (select : Selected targets codes L R x y)
    (derive : Consequence x y flow result) :
    Asset.History boot code plan ctor slots ds r w targets codes P L R d x y flow result
      .manual false :=
  Asset.history (header := header) (domain := .manual) (xy := false)
    c services l m select law derive True.intro True.intro

-- Proving x ≠ y and y ≠ z cannot settle x ≠ z.
example {result : TripleRule σ} (select : TripleSelected targets codes L R T x y z)
    (derive : TripleConsequence x y z flow result)
    (xy : Timed.Initially ctor (fun a => x a ≠ y a))
    (yz : Timed.Initially ctor (fun a => y a ≠ z a))
    (cs : PairCertificate boot code plan ctor slots pairs safe p events ds gs [] [])
    (sv : PairHistory.WithServices boot code plan ctor slots pairs safe p events ds gs [] []
      targets codes P)
    (flowProof : PairHistory.Flow ds slots pairs d header flow) :
    TripleHistory boot code plan ctor slots ds [] [] targets codes P L R T d x y z flow result
      .scalar true false true := by
  fail_if_success have wrong : Asset.Distinct ctor x z true := xy
  fail_if_success have wrong : Asset.Distinct ctor x z true := True.intro
  exact Asset.tripleHistory (header := header) (domain := .scalar) (xy := true) (xz := false) (yz := true)
    cs sv l m t select flowProof derive
    ⟨rfl,rfl⟩ xy True.intro yz

end TestPairDomain
