import Hence.IR.Auto.Batch.PairCertificate
import Hence.IR.Auto.Batch.History

/-! Reuse the pair history engine for a Fixed client with a scalar layout.
The additional mathematical table is identically zero and has no endpoints.
No slot or runtime instruction is added to the verified images. -/
namespace Hence.IR.Auto.Batch.PairCertificate
open EVM DSL.Fixed FrameProof

private theorem constant {σ : Type} (P : Prop) (ds : List (Endpoint σ)) :
    Stable (fun _ => P) ds := by
  intro d _ s c xs h _
  induction d.admit s c xs with
  | done => exact h
  | call _ _ ih => exact fun reply => ih reply
  | _ => trivial

theorem scalar {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {Safe : σ → Prop} {router : Bucket.Plan} {events : List Event}
    {ds : List (Endpoint σ)} {gs : List (Coverage.Group σ)}
    (cert : Timed.Certified boot code plan ctor slots Safe router events ds gs (Views.ready slots Safe))
    (disjoint : ∀ a, (slots a).length ≤ 2^161)
    (preserved : Stable Safe ds)
    (bounded : Stable (Words slots) ds)
    (regular : Coverage.Proofs code router slots events ds gs) :
    PairCertificate boot code plan ctor slots (fun _ _ _ => 0) Safe router events ds gs [] [] := by
  refine ⟨?_, cert.runtime.routed, disjoint, preserved, bounded, constant _ _,
    fun _ => constant _ _, fun _ h d m => .inl (regular.member h d m), cert.supplied, ?_, ?_, ?_⟩
  · simpa only [eq_self, and_true] using cert.constructor
  · intro d mem; contradiction
  · intro d mem; contradiction
  · simpa only [List.append_nil] using cert.runtime.partition

end Hence.IR.Auto.Batch.PairCertificate
