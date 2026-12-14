import FormalEVM.Stable.Flow
import FormalEVM.Stable.Setup

namespace FormalEVM.Stable.Batch
open World World.Execution
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

variable {p q : Process} {targets : List Address} {t : Transfer} {cost : Nat}
variable {k : Token.Scope} {s : DSL.State} {R : Prop}

/-- Running from the first instruction that prepares a token payment to
    the next return address. The same rule establishes safety for any
    gas budget and totality when the indicated DSL calls can succeed. -/
theorem pay (installed : image p = code) (pool : p.env.owner.val = 257)
    (mutable : p.env.readOnly = false) (prior : Flow p q targets)
    (prep : Prepared q cost t) (small : cost ≤ 100) (pos : t.Valid)
    (cert : t.site.Enabled k s p) (fresh : t.target ∉ targets)
    (fund : R → 37800 ≤ q.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧ t.Verified s) :
    (V1.Abort q ∧ ¬R) ∨ ∃ r, Path q r ∧ Flow p r (targets ++ [t.target]) ∧
      One t k s p q r cost ∧ (R → q.env.gas ≤ r.env.gas + 37249) := by
  by_cases low : q.env.gas < cost
  · refine .inl ⟨.exception (prep.low low),?_⟩
    intro h
    have := (fund h).1
    omega
  let w := V1.spend q cost
  have paid : Path q (t.atCall w) := prep.path (Nat.le_of_not_gt low)
  have ok : t.site.Enabled k s w := (prior.enable cert fresh).move rfl rfl rfl
  have live : R → 37700 ≤ w.env.gas ∧ w.journal.depth+1 ≤ 1024 ∧ t.Verified s := by
    intro h
    obtain ⟨enough,depth,can⟩ := fund h
    refine ⟨?_,?_,can⟩
    · change 37700 ≤ q.env.gas - cost; omega
    · change q.journal.depth+1 ≤ 1024; rw [prior.depth]; exact depth
  have owner : w.env.owner.val = 257 := (congrArg Fin.val prior.owner).trans pool
  rcases pos.dispatch (p := w) (prior.image installed) ok owner (prior.mode.trans mutable) R live with
    ⟨fail,no⟩|⟨out,result,yes,path,cap⟩
  · exact .inl ⟨fail.prev paid,no⟩
  · refine .inr ⟨_,paid.trans path,prior.grow result yes,
      prior.payment pool mutable result yes,?_⟩
    intro h
    have le : q.env.gas-cost ≤ (t.after w out).env.gas + 37149 := cap h
    omega

/-- Handle the gas and read-only checks at the lock entry uniformly. -/
theorem start {pc : Nat} {m : Bytes} (installed : image p = code)
    (cpu : p.cpu = ⟨pc,[0,1],m⟩) (loc : pc = 341 ∨ pc = 1133)
    (straight : p.env.readOnly = false → Straight p cost q)
    (fund : R → cost ≤ p.env.gas ∧ p.env.readOnly = false) :
    (V1.Abort p ∧ ¬R) ∨ Path p q ∧ p.env.readOnly = false := by
  cases mode : p.env.readOnly with
  | true =>
    exact .inl ⟨denied installed cpu loc mode,fun h => Bool.noConfusion (mode.symm.trans (fund h).2)⟩
  | false =>
    by_cases low : p.env.gas < cost
    · exact .inl ⟨.exception ((straight mode).low low),fun h => Nat.not_lt_of_ge (fund h).1 low⟩
    · exact .inr ⟨(straight mode).path (Nat.le_of_not_gt low),rfl⟩

end FormalEVM.Stable.Batch
