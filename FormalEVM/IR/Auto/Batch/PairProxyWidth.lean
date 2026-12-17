import FormalEVM.IR.Auto.Batch.PairProxy

/-! Derive a return-buffer bound from the DSL of local implementations.
    No bound on a computed EVM outcome is assumed. Local Metered certificates
    rule out revert strings and constrain successful output to the source. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution DSL.Fixed FrameProof Coverage PairHistory
open Proof.Account.Proxy

attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {σ : Type} {d : Endpoint σ} {ds : List (Endpoint σ)} {f : World.Frame}
  {j : State} {a : σ} {gs : List (Group σ)} {p : Bucket.Plan} {slots : σ → List Nat}
  {guarded : Bool}

/-- Either supported proxy can forward a single word. Prove this on the
    source body rather than assuming that the ABI header is truthful. -/
def FitsReply (d : Endpoint σ) :=
  ∀ s c xs, Flow.All (fun r => r.values.length ≤ 1) (d.admit s c xs)

def Replies (ds : List (Endpoint σ)) := ∀ d ∈ ds, FitsReply d

theorem Replies.nil : Replies ([] : List (Endpoint σ)) := by simp [Replies]

theorem Replies.cons (head : FitsReply d) (tail : Replies ds) : Replies (d :: ds) := by
  intro e mem
  rcases List.mem_cons.mp mem with rfl|member
  · exact head
  · exact tail e member

variable {name : String} {ts : List Field} {out : Atom}

theorem FitsReply.query {fn : σ → Context → Args ts (Flow Nat)} :
    FitsReply (DSL.Fixed.query name ts out fn) := by
  intro s c xs
  unfold Endpoint.admit
  split
  · refine Flow.All.bind fun _ => Flow.All.bind fun _ => Flow.All.ret ?_
    exact Nat.le_refl _
  · trivial

theorem FitsReply.ack {fn : σ → Context → Args ts (Flow (DSL.Fixed.Result σ))} :
    FitsReply (ackAction name ts fn) := by
  intro s c xs
  unfold Endpoint.admit
  split
  · exact Flow.All.bind fun _ => Flow.All.ret (Nat.le_refl _)
  · trivial

theorem FitsReply.action {fn : σ → Context → Args ts (Flow (DSL.Fixed.Result σ))}
    (ok : ∀ s c, Inputs (Flow.All (fun r : DSL.Fixed.Result σ => r.values.length ≤ 1)) ts (fn s c)) :
    FitsReply (DSL.Fixed.action name ts fn) := by
  intro s c xs
  unfold Endpoint.admit
  split
  next valid => exact (ok s c).applied valid
  · trivial

macro "verify_proxy_replies" : tactic =>
  `(tactic| (
    repeat' first
      | exact Replies.nil
      | refine Replies.cons ?_ ?_
      | exact FitsReply.query
      | exact FitsReply.ack
      | (apply FitsReply.action; intro s c; preserve_flow [] [])
    all_goals fail "could not bound a proxy implementation reply by one ABI word"))

private theorem limited {cost need : Nat} {exit : World.Exit} {t : State}
    (paid : Charge j f t exit cost need) (size : (World.Calls.data exit).length ≤ 32) :
    ∃ o, World.Execution.run j f = some o ∧ (World.Calls.data o.exit).length ≤ 32 := by
  obtain ⟨o,ran⟩ := paid.existsReceipt
  refine ⟨o,ran,?_⟩
  rcases paid.current ran with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact Nat.zero_le _
  · exact size

private theorem bounded {prog : Flow (DSL.Fixed.Result σ)} {acts : Bool}
    (ok : Flow.All (fun r => r.values.length ≤ 1) prog)
    (cert : Metered j f acts prog) :
    ∃ o, World.Execution.run j f = some o ∧ (World.Calls.data o.exit).length ≤ 32 := by
  cases cert with
  | staticViolation _ _ failed => exact ⟨_,failed,Nat.zero_le _⟩
  | rejected bill =>
    obtain ⟨_,_,paid⟩ := bill
    exact limited paid (Nat.zero_le _)
  | returned r _ bill =>
    obtain ⟨_,_,paid⟩ := bill
    apply limited paid
    change (payload r.values).length ≤ 32
    rw [payload_size]
    exact Nat.mul_le_mul_left 32 (show r.values.length ≤ 1 from ok)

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
