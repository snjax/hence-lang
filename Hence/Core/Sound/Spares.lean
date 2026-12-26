import Hence.Core.Sound.Open

/-! What one call does to the storage of a contract, in plain words. All of it follows from what `Explained` says about
the visit. -/
namespace Hence.Core.Open
open EVM (Bytes Hash)
open World.Calls World.Execution Sound

/-- What one call of a contract does to its storage. Every change of a slot is an assignment of the specification: `storage`
    names the entry in this slot whose value differs, and `Package.Acts` says there that the state afterwards is the one that
    the specification gives to this call. -/
structure Visit.Spares [Hash] (asked : List Bytes) (v : Visit) : Prop where
  /-- A call that fails changes nothing. -/
  failed : v.result.exit.success = false → v.result.pending = v.world
  /-- While the contract waits for another one and leaves no method open, a call of it fails. The storage need not make sense
      at such a moment, so `storage` does not speak about it. -/
  closed : v.contract.package.At asked (prior v.frame.owner v.world v.frame) (.busy none) → v.result.exit.success = false
  /-- All transient storage of the contract is as before. -/
  transient : v.result.pending.ledger.state.transient v.frame.owner = v.world.ledger.state.transient v.frame.owner
  /-- In a state `s` the call ends in a state `t`, and every slot keeps its value unless an entry lies there that is
      different in `s` and `t`. What was called back meanwhile is a visit of its own, so its changes are in `t` too. -/
  storage : ∀ φ s, v.contract.package.At asked (prior v.frame.owner v.world v.frame) φ → φ.state? = some s →
    ∃ ψ t, v.contract.package.Acts asked v.world v.frame φ v.talks v.result ψ ∧
      v.contract.package.At asked (account v.frame.owner v.result.pending) ψ ∧ ψ.state? = some t ∧
      ∀ k, v.result.pending.ledger.state.current v.frame.owner k ≠ v.world.ledger.state.current v.frame.owner k →
        ∃ T ks, v.contract.package.Lies asked T ks k ∧ s T ks ≠ t T ks

variable [H : Hash] {asked : List Bytes} {v : Visit}

private theorem walk_fails {P : Package} {me : World.Address} {now : Nat} {φ : Phase} {why : Spec.Failure} {f g : Spec.Flow} {vs : List Talk}
    (walk : P.Walk asked me now φ f vs g) (fails : f = .fail why) : g = .fail why := by
  induction walk with
  | nil => exact fails
  | skip _ _ ih => exact ih fails
  | shut | window => cases fails

theorem Visit.Meets.spares (h : v.Meets asked) (confined : v.contract.package.Confined) : v.Spares asked := by
  obtain ⟨φ,at_,_⟩ := h.phase
  obtain ⟨ψ,acts,_⟩ := h.acts φ at_
  refine ⟨fun fail => ?_,fun at_ => ?_,?_,fun φ s at_ is => ?_⟩
  · cases acts with
    | short _ _ back | static _ _ _ back | unhelped _ _ _ back | failed _ _ _ _ _ _ back => exact back
    | done _ _ exit => rw [exit] at fail; cases fail
  · obtain ⟨ψ,acts,_⟩ := h.acts _ at_
    cases acts with
    | short _ exit | static _ _ exit | unhelped _ _ exit => rw [exit]; rfl
    | failed _ _ _ _ _ exit => rw [exit]; exact Abi.exit_fails
    | done _ walk => cases walk_fails walk rfl
  · cases acts with
    | short _ _ back | static _ _ _ back | unhelped _ _ _ back | failed _ _ _ _ _ _ back => rw [back]
    | done _ _ _ _ transient => exact transient
  · obtain ⟨ψ,acts,after⟩ := h.acts φ at_
    have ⟨t,there⟩ : ∃ t, ψ.state? = some t := by
      cases acts with
      | short | static | unhelped | failed => exact ⟨s,is⟩
      | done r =>
        match φ with
        | .idle _ => exact ⟨_,rfl⟩
        | .busy none => cases is
        | .busy (some _) => exact ⟨_,rfl⟩
    exact ⟨ψ,t,acts,after,there,confined.changes at_ after is there⟩

end Hence.Core.Open
