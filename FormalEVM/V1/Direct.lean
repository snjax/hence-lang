import FormalEVM.V1.System
import FormalEVM.Token.Visit

namespace FormalEVM.V1
open World World.Execution
set_option maxRecDepth 12000

variable {k : Scopes} {z : System} {j : State} {f : Frame}

theorem Linked.opening (h : Linked k j z) (o : Opening) : Linked k (o.enter j) z :=
  ⟨h.installed,h.tokenA,h.tokenB,h.pool.stable rfl rfl rfl,
    fun c hc => h.left c hc,fun c hc => h.right c hc,h.valid⟩

private theorem Asset.generic {s : DSL.State} (h : Asset s) : Vault.Asset 256 s :=
  ⟨h.reachable,h.unapproved⟩

theorem Linked.visitA (h : Linked k j z) (v : Token.External.Visit 256 30 k.left f) :
    ∃ out t, run j f = some out ∧ Token.External.Direct 256 k.left z.left t j f out ∧
      Linked k out.pending {z with left := t} := by
  obtain ⟨out,t,exec,step⟩ := v.exec (by decide) h.tokenA h.valid.left.generic h.left
  have pool := step.unaffected (asset := 256) (by rw [v.owner]; decide)
  refine ⟨out,t,exec,step,by rw [step.code]; exact h.installed,
    by rw [step.code]; exact h.tokenA,by rw [step.code]; exact h.tokenB,
    h.pool.stable (congrFun pool 0) (congrFun pool 1) (congrFun pool 2),
    ?_,step.keeps (by rw [v.owner]; decide) h.right,h.valid.pool,
    ⟨step.asset.reachable,step.asset.unapproved⟩,h.valid.right,
    Nat.le_trans h.valid.coverA step.covered,h.valid.coverB,h.valid.shares,h.valid.base,h.valid.zero⟩
  rw [←v.owner]; exact step.rep

theorem Linked.visitB (h : Linked k j z) (v : Token.External.Visit 256 40 k.right f) :
    ∃ out t, run j f = some out ∧ Token.External.Direct 256 k.right z.right t j f out ∧
      Linked k out.pending {z with right := t} := by
  obtain ⟨out,t,exec,step⟩ := v.exec (by decide) h.tokenB h.valid.right.generic h.right
  have pool := step.unaffected (asset := 256) (by rw [v.owner]; decide)
  refine ⟨out,t,exec,step,by rw [step.code]; exact h.installed,
    by rw [step.code]; exact h.tokenA,by rw [step.code]; exact h.tokenB,
    h.pool.stable (congrFun pool 0) (congrFun pool 1) (congrFun pool 2),
    step.keeps (by rw [v.owner]; decide) h.left,?_,h.valid.pool,h.valid.left,
    ⟨step.asset.reachable,step.asset.unapproved⟩,h.valid.coverA,
    Nat.le_trans h.valid.coverB step.covered,h.valid.shares,h.valid.base,h.valid.zero⟩
  rw [←v.owner]; exact step.rep

end FormalEVM.V1
