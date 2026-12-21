import Hence.IR.Auto.Batch.PairGroups
import Hence.IR.Auto.Batch.PairInvariant
import Hence.IR.Auto.Batch.PairQuery
import Hence.IR.Auto.Batch.PairWrites

/-! Deployment and method certificates for a Fixed contract with a binary table.
The prefix lies below every pair key. Different address pairs can share a key.
Reads and delegated spends retain the cell agreement conditions of their links.
No claim about a sequence of calls follows from coverage alone. -/
namespace Hence.IR.Auto.Batch
open EVM DSL.Fixed FrameProof

variable {guarded : Bool} {σ : Type}

def RegularEntry (code : Bytes) (router : Bucket.Plan) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (events : List Event) (guarded : Bool)
    (g : Coverage.Group σ) (d : Endpoint σ) :=
  Coverage.Linked code router slots events g.mode d guarded ∨
  (g.mode = .acknowledged (fun _ => True) ∧ Accounts.spends d.header = false ∧
    ∃ barrier, PairWrites.Delayed false barrier events slots pairs code router d guarded)

def PairEntry (code : Bytes) (router : Bucket.Plan) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (events : List Event) (guarded : Bool) (d : Endpoint σ) :=
  PairWrites.Linked events slots pairs code router d guarded ∨
    ∃ barrier, PairWrites.Delayed true barrier events slots pairs code router d guarded

structure PairCertificate (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairBase : σ → Nat → Nat → Nat) (Safe : σ → Prop)
    (router : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Coverage.Group σ)) (r w : List Nat) (guarded : Bool := true) : Prop where
  installed : Timed.Verified boot code plan ctor slots (fun a => Safe a ∧ pairBase a = fun _ _ => 0)
  routed : ∃ rows, FixedEntry.Checked code router (ds.map Endpoint.header) rows guarded
  disjoint : ∀ a, (slots a).length ≤ 2^161
  preserved : Stable Safe ds
  bounded : Stable (Words slots) ds
  boundedPairs : Stable (fun a => ∀ x y, pairBase a x y < 2^256) ds
  unchanged : PairInvariant.Preserves pairBase (pick ds (gs.flatMap Coverage.Group.indices))
  regular : ∀ g ∈ gs, ∀ d ∈ pick ds g.indices, RegularEntry code router slots pairBase events guarded g d
  supplied : Coverage.Supplied (Views.ready slots Safe) slots gs
  readers : ∀ d ∈ pick ds r, PairQuery.Linked pairBase code router d guarded
  writers : ∀ d ∈ pick ds w, PairEntry code router slots pairBase events guarded d
  partition : (gs.flatMap Coverage.Group.indices ++ r ++ w).Perm (List.range ds.length)

/-- Every source endpoint has a proof for this runtime and router. The first
branch carries membership in precisely the set covered by `unchanged`. -/
theorem PairCertificate.coverage {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairBase : σ → Nat → Nat → Nat} {Safe : σ → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Coverage.Group σ)} {r w : List Nat}
    (cert : PairCertificate boot code plan ctor slots pairBase Safe router events ds gs r w guarded) :
    ∀ d ∈ ds,
      (d ∈ pick ds (gs.flatMap Coverage.Group.indices) ∧
        ∃ g ∈ gs, d ∈ pick ds g.indices ∧ RegularEntry code router slots pairBase events guarded g d) ∨
      (d ∈ pick ds r ∧ PairQuery.Linked pairBase code router d guarded) ∨
      (d ∈ pick ds w ∧ PairEntry code router slots pairBase events guarded d) :=
  PairGroups.partition cert.regular cert.readers cert.writers cert.partition

end Hence.IR.Auto.Batch
