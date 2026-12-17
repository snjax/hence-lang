import FormalEVM.IR.Auto.Batch.PairProxyReturns

/-! Derive a return-buffer bound from the DSL of local implementations.
    No bound on a computed EVM outcome is assumed. Both successful output and
    typed failures have to fit the one-word buffer of the simple proxy. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution DSL.Fixed FrameProof Coverage PairHistory
open Proof.Account.Proxy

attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {σ : Type} {d : Endpoint σ} {ds : List (Endpoint σ)} {f : World.Frame}
  {j : State} {a : σ} {gs : List (Group σ)} {p : Bucket.Plan} {slots : σ → List Nat}
  {guarded : Bool}

/-- A local implementation can revert with typed data, including on
    an ACK method. Check both exit paths against the ordinary proxy buffer. -/
abbrev FitsReply (d : Endpoint σ) := FitsMethod d 32
abbrev Replies (ds : List (Endpoint σ)) := ReplyBound ds 32

macro "verify_proxy_replies" : tactic => `(tactic| verify_reply_bound)

private theorem limited {cost need : Nat} {exit : World.Exit} {t : State}
    (paid : Charge j f t exit cost need) (size : (World.Calls.data exit).length ≤ 32) :
    ∃ o, World.Execution.run j f = some o ∧ (World.Calls.data o.exit).length ≤ 32 := by
  obtain ⟨o,ran⟩ := paid.existsReceipt
  refine ⟨o,ran,?_⟩
  rcases paid.current ran with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact Nat.zero_le _
  · exact size

private theorem bounded {prog : Flow (DSL.Fixed.Result σ)} {acts : Bool}
    (ok : FitsFlow 32 (fun r => 32 * r.values.length ≤ 32) prog)
    (cert : Metered j f acts prog) :
    ∃ o, World.Execution.run j f = some o ∧ (World.Calls.data o.exit).length ≤ 32 := by
  cases cert with
  | staticViolation _ _ failed => exact ⟨_,failed,Nat.zero_le _⟩
  | rejected bill =>
    obtain ⟨_,_,paid⟩ := bill
    exact limited paid (Nat.zero_le _)
  | explained _ bill =>
    obtain ⟨_,_,paid⟩ := bill
    exact limited paid ok
  | returned r _ bill =>
    obtain ⟨_,_,paid⟩ := bill
    apply limited paid
    change (payload r.values).length ≤ 32
    rw [payload_size]
    exact ok

/-- This produces an actual child execution for every frame, even on
    malformed calldata, a static write or a gas exception. -/
theorem Replies.run {r w : List Nat} (small : Replies ds) (localOnly : localRows gs = true)
    (classified : Classification p ds (groups gs r w) slots j a f guarded) :
    ∃ o, World.Execution.run j f = some o ∧ (World.Calls.data o.exit).length ≤ 32 := by
  cases classified with
  | busy _ bill | unknown _ _ bill | malformed _ _ _ _ bill => exact limited bill (Nat.zero_le _)
  | selected _ mem _ _ membership selected checked =>
    have localGroup : localRows (groups gs r w) = true := by
      simpa only [localRows,groups,List.all_cons,Mode.calls,Bool.not_false,Bool.true_or,
        Bool.true_and] using localOnly
    have leaf := List.all_eq_true.mp localGroup _ membership
    apply bounded (small _ mem _ _ _) (checked.metered ?_)
    have empty := Bool.or_eq_true_iff.mp leaf
    rcases empty with no|empty
    · simpa using no
    · simp [pick,List.isEmpty_iff.mp empty] at selected

end FormalEVM.IR.Auto.Batch.PairProxy
