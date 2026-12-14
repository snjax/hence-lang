import FormalEVM.Stable.SeedSettlement

namespace FormalEVM.Stable.Seed
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 850000

variable {k : Scopes} {z : System} {p : Process}

private theorem fund (loc : AtPool p.env) (rw : p.env.readOnly = false) (f : Funded z p) :
    114000 ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧ p.env.readOnly = false ∧
    (Batch.a p).Verified (z.tokens 30) ∧ (Batch.b p).Verified (z.tokens 40) ∧
    (Batch.c p).Verified (z.tokens 50) := by
  obtain ⟨depth,gas,u,v,w,ca,cb,cc⟩ := f
  rw [←loc.fixed] at ca cb cc
  exact ⟨Nat.le_trans (by decide) gas,depth,rw,⟨u,ca⟩,⟨v,cb⟩,⟨w,cc⟩⟩

/-- From the pool's first transient write every gas budget and calldata suffix
    either rolls the transaction back to the supplied checkpoint or installs
    new books for the pool and all three tokens. A funded call must commit. -/
theorem resolve (h : Linked k p.journal z) (loc : AtPool p.env)
    (scope : Tracked k p.env.sender.val) (ok : Allowed p.env z.pool)
    (rw : p.env.readOnly = false) (cpu : p.cpu = ⟨341,[0,1],[]⟩) (entry : State) :
    (V1.Abort p ∧ ¬ Funded z p) ∨ ∃ r, eval entry p = some r ∧ Receipt k z p r := by
  have installed : image p = code := h.image loc
  by_cases bound : Batch.fits (Pure.input p.env)
  · have small : Batch.n p < EVM.modulus := by
      change Batch.n p * 10^12 < EVM.modulus at bound
      omega
    have a : (Batch.a p).site.Enabled (k 30) (z.tokens 30) p :=
      h.enabled scope loc.owner (.inl rfl) rfl rfl rfl bound
    have b : (Batch.b p).site.Enabled (k 40) (z.tokens 40) p :=
      h.enabled scope loc.owner (.inr (.inl rfl)) rfl rfl rfl small
    have c : (Batch.c p).site.Enabled (k 50) (z.tokens 50) p :=
      h.enabled scope loc.owner (.inr (.inr rfl)) rfl rfl rfl small
    rcases Batch.seedDetailed installed cpu loc.fixed bound a b c (Funded z p)
        (fund loc rw) with fail|⟨q,path,paid,witness,cap⟩
    · exact .inl fail
    · exact finish h loc ok bound paid (seen witness) path cap entry
  · exact .inl ⟨Batch.overflow installed cpu bound,fun f => bound f.fits⟩

end FormalEVM.Stable.Seed
