import FormalEVM.Token.VaultOutside
import FormalEVM.Token.External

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
