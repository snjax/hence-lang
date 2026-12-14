import FormalEVM.Token.Vault
import FormalEVM.Token.External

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

namespace FormalEVM.Token
open World World.Execution

variable {pool : Nat} {keys : Scope} {s t : DSL.State}

theorem Explains.outside {a : Message} {st : EVM.Storage.State} {image : EVM.Bytes}
    (explanation : Explains image keys a st s t) (h : Vault.Asset pool s)
    (other : a.env.caller ≠ pool) :
    Vault.Asset pool t ∧ Vault.held pool s ≤ Vault.held pool t := by
  cases explanation with
  | rejected => exact ⟨h,Nat.le_refl _⟩
  | @decoded m out next _ _ spec _ =>
    have safe := h.outside other ((spec out next).mpr ⟨rfl,rfl⟩)
    cases (a.eval image st).1 with
    | done reverted _ _ =>
      cases reverted
      · exact safe
      · exact ⟨h,Nat.le_refl _⟩
    | _ => exact ⟨h,Nat.le_refl _⟩

namespace External

structure Direct (pool : Nat) (keys : Scope) (s t : DSL.State) (j : State)
    (f : Frame) (a : Outcome) : Prop where
  summary : Summary keys s j f a
  step : Reported (j.ledger.code f.codeAt) keys (message j f) (project j f.owner) s t
  rep : Represents keys (project a.pending f.owner) t
  asset : Vault.Asset pool t
  covered : Vault.held pool s ≤ Vault.held pool t

/-- Execution through the same world machine as the pool. Caller identity
    excludes the pool. Calldata, gas, value and static mode are unrestricted. -/
theorem Reported.outside {a : Message} {st : EVM.Storage.State} {image : EVM.Bytes}
    (report : Reported image keys a st s t) (h : Vault.Asset pool s)
    (other : a.env.caller ≠ pool) :
    Vault.Asset pool t ∧ Vault.held pool s ≤ Vault.held pool t := by
  cases report with
  | plain explain => exact explain.outside h other
  | view => exact ⟨h,Nat.le_refl _⟩

theorem Configured.direct {j : State} {f : Frame}
    (ready : Configured keys s j f) (h : Vault.Asset pool s) (other : f.sender.val ≠ pool) :
    ∃ a t, run j f = some a ∧ Direct pool keys s t j f a := by
  obtain ⟨a,ran,summary⟩ := ready.exec
  obtain ⟨t,step,_,rep⟩ := summary.history
  obtain ⟨asset,held⟩ := step.outside h other
  exact ⟨a,t,ran,summary,step,rep,asset,held⟩

theorem Ready.direct {j : State} {f : Frame}
    (ready : Ready keys s j f) (h : Vault.Asset pool s) (other : f.sender.val ≠ pool) :
    ∃ a t, run j f = some a ∧ Direct pool keys s t j f a :=
  ready.configured.direct h other

end External
end FormalEVM.Token
