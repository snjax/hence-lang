import FormalEVM.Token.Vault

namespace FormalEVM.Vault
open DSL
open DSL.Examples (Token)
set_option maxRecDepth 12000
set_option maxHeartbeats 420000

variable {pool sender : Nat} {s t : State}

private theorem moveHeld {src dst n : Nat} (protectedBalance : src = pool → n = 0) :
    held pool s ≤ held pool (move s (Token.bal src) (Token.bal dst) n) := by
  by_cases target : dst = pool
  · subst dst
    by_cases source : src = pool
    · simp [held,move,credit,replace,source,protectedBalance source]
    · simp [held,move,credit,replace,Token.bal,source]
  · by_cases source : src = pool
    · simp [held,move,credit,replace,Token.bal,source,target,protectedBalance source]
    · simp [held,move,credit,replace,Token.bal,source,target]

/-- The owner of this balance is a contract that authorizes no spender.
    All other users can still approve spenders and send arbitrary amounts
    to this address. Its token balance can only stay constant or increase. -/
private theorem Asset.request (h : Asset pool s) (other : sender ≠ pool)
    (r : Token.Request) (ro : Bool) :
    (∀ who, r.after s sender ro (Token.limit pool who) = 0) ∧
    held pool s ≤ held pool (r.after s sender ro) := by
  have same : (∀ who, s (Token.limit pool who) = 0) ∧ held pool s ≤ held pool s :=
    ⟨h.unapproved,Nat.le_refl _⟩
  cases r with
  | query _ => exact same
  | approve dst n =>
    rw [Token.Request.after,Token.approveNext]
    split
    · constructor
      · intro who; simpa [replace,Token.limit,other] using h.unapproved who
      · simp [held,replace,Token.limit,Token.bal]
    · exact same
  | transfer dst n =>
    rw [Token.Request.after,Token.sendNext]
    split
    · refine ⟨fun who => ?_,moveHeld (fun eq => (other eq).elim)⟩
      simpa [move,credit,replace,Token.bal,Token.limit] using h.unapproved who
    · exact same
  | transferFrom src dst n =>
    rw [Token.Request.after,Token.fromNext]
    split
    · next ok =>
      have secure : src.val = pool → n.val = 0 := by
        intro eq
        have cap := ok.1
        rw [eq,h.unapproved] at cap
        omega
      constructor
      · intro who
        simp [move,credit,replace,Token.limit,Token.bal]
        unfold Token.spend
        split
        · exact h.unapproved who
        · next spent =>
          have different : src.val ≠ pool := fun eq => spent (.inl (secure eq))
          simpa [replace,Token.limit,different] using h.unapproved who
      · have steady : held pool s = held pool (Token.spend s src.val sender n.val) := by
          simp only [Token.spend]
          split <;> simp [held,replace,Token.limit,Token.bal]
        exact Nat.le_trans (Nat.le_of_eq steady) (moveHeld secure)
    · exact same

theorem Asset.outside {name : String} {args : List Nat} {ro : Bool} {out : Outcome}
    (h : Asset pool s) (other : sender ≠ pool)
    (call : Token.admits name {args,sender,read := s,static := ro} [] out t) :
    Asset pool t ∧ held pool s ≤ held pool t := by
  have reach : Token.Reachable t := .call h.reachable call
  have wire : sender < 2^160 := of_decide_eq_true call.2.1
  have step := call.2.2.2
  cases found : DSL.Examples.Token.method name with
  | none =>
    rw [found] at step
    rw [←step.2.2]
    exact ⟨h,Nat.le_refl _⟩
  | some m =>
    cases acc : m.toSignature.accepts args with
    | false =>
      simp [found,Method.execute,acc,Plan.realizes] at step
      rw [←step.2]
      exact ⟨h,Nat.le_refl _⟩
    | true =>
      obtain ⟨r,rfl,rfl⟩ := Token.Request.covers found acc
      obtain ⟨pre,limits⟩ := h.reachable.valid
      obtain ⟨_,rfl⟩ := (Token.Request.exact_iff r pre limits wire).mp call
      have safe := h.request other r ro
      exact ⟨⟨reach,safe.1⟩,safe.2⟩

end FormalEVM.Vault
