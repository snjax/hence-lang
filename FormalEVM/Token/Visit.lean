import FormalEVM.Token.VaultCalls
import FormalEVM.World.Series

namespace FormalEVM.Token.External
open World World.Execution

/-- The frame operates on the token's own storage. Whether the call actually
    succeeds is decided by execution and the ERC-20 specification. -/
structure Visit (pool : Nat) (asset : Address) (keys : Scope) (f : Frame) : Prop where
  owner : f.owner = asset
  target : f.codeAt = asset
  external : f.sender.val ≠ pool
  covers : ∀ j m, Decodes m (Pure.input f) → Covers keys (Pure.input f) (context j f) m

variable {pool : Nat} {asset : Address} {keys : Scope} {f : Frame}
  {s t : DSL.State} {j : State} {a : Outcome}

theorem Visit.profile (v : Visit pool asset keys f) (native : Calls.precompile asset = false)
    (installed : Profile (j.ledger.code asset)) (valid : Vault.Asset pool s)
    (rep : Represents keys (project j asset) s) :
    ∃ a t, run j f = some a ∧ Direct pool keys s t j f a := by
  have ready : Configured keys s j f :=
    ⟨by rw [v.target]; exact native,by rw [v.target]; exact installed,
      valid.reachable,by rw [v.owner]; exact rep,v.covers j⟩
  exact ready.direct valid v.external

theorem Visit.exec (v : Visit pool asset keys f) (native : Calls.precompile asset = false)
    (installed : j.ledger.code asset = code) (valid : Vault.Asset pool s)
    (rep : Represents keys (project j asset) s) :
    ∃ a t, run j f = some a ∧ Direct pool keys s t j f a := by
  have ready : Ready keys s j f :=
    ⟨by rw [v.target]; exact native,by rw [v.target]; exact installed,
      valid.reachable,by rw [v.owner]; exact rep,v.covers j⟩
  exact ready.direct valid v.external

theorem Direct.code (step : Direct pool keys s t j f a) :
    a.pending.ledger.code = j.ledger.code := by
  rw [step.summary.isolated]
  rfl

theorem Direct.unaffected (step : Direct pool keys s t j f a)
    (other : asset ≠ f.owner) :
    (project a.pending asset).current = (project j asset).current := by
  rw [step.summary.isolated]
  simp only [project,patch,ite_eq_right other]

theorem Direct.keeps {k : Scope} {z : DSL.State} (step : Direct pool keys s t j f a)
    (other : asset ≠ f.owner) (r : Represents k (project j asset) z) :
    Represents k (project a.pending asset) z := by
  intro key tracked
  exact (congrFun (step.unaffected other) key.slot).trans (r key tracked)

end FormalEVM.Token.External
