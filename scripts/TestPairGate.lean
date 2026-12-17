import FormalEVM.IR.Auto.Batch.PairGate

namespace TestPairGate
open FormalEVM EVM IR.Auto IR.Auto.Batch FrameProof Coverage PairHistory PairProxy
open World.Execution Proof.Account.Proxy

-- PUSH0 TLOAD PUSH1 6 JUMPI STOP JUMPDEST PUSH0 PUSH0 REVERT.
def guarded : Bytes := [95,92,96,6,87,0,91,95,95,253]
example : Gate.Installed guarded 6 :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,by decide⟩,⟨rfl,rfl,rfl,rfl⟩⟩

-- A real legacy proxy checks the selector at instruction 1, not the lock.
example (d : Config) (pc : Nat) : ¬ Gate.Installed d.runtime pc := by
  intro gate
  exact (show (53 : Nat) ≠ 92 by decide) gate.gate.load

variable {σ : Type} {m : Model σ} {j : State} {f : World.Frame}
  {a : σ} {entries : List PairScope.Key}

-- Owner certification and implementation certification cannot be exchanged.
example (cert : m.Verified) (policy : m.guarded = false → localRows m.gs = true)
    (_implementation : Gate.Installed m.code 6) (pc : Nat)
    (host : Gate.Installed (j.ledger.code f.owner) pc) :
    m.SafeHost (j.ledger.code f.owner) := by
  fail_if_success exact Model.safeHost cert _implementation policy
  exact Model.safeHost cert host policy

-- Direct entry with a remote method is rejected even with a host gate.
example (off : m.guarded = false) (remote : localRows m.gs = false) :
    ¬ (m.guarded = false → localRows m.gs = true) := by simp [off,remote]

-- A host certificate saturates all possible frames. Support is needed for
-- totality alone. Mutating the key domain invalidates the proof.
example (safe : m.SafeHost (j.ledger.code f.owner))
    (image : j.ledger.code f.codeAt = m.code)
    (native : World.Calls.precompile f.codeAt = false)
    (unlocked : m.guarded = false → ¬ Gate.locked j f.owner)
    (disjoint : apart entries = true)
    (keys : PairScope.keys m.ds m.r m.w f ⊆ entries)
    (pre : m.tracks (PairScope.scope entries) a (project j f.owner))
    (world : SupportedAt m.ds (groups m.gs m.r m.w) j a f) :
    (∃ o, World.Execution.run j f = some o) ∧
    ∀ o, World.Execution.run j f = some o →
      (project o.pending f.owner).current tag = (project j f.owner).current tag := by
  fail_if_success
    have _ := safe rfl image native unlocked (entries := []) rfl keys pre
  have checked := safe rfl image native unlocked disjoint keys pre
  exact ⟨checked.1 world,fun o run => (checked.2 o run).choose_spec.2.2⟩

end TestPairGate
