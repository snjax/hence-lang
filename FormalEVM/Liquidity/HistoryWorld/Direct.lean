import FormalEVM.Liquidity.System
import FormalEVM.Token.Visit

namespace FormalEVM.Liquidity
open World World.Execution
set_option maxRecDepth 12000

variable {k : Scopes} {z : System} {j : State} {f : Frame}

theorem Linked.opening (h : Linked k j z) (o : Opening) : Linked k (o.enter j) z :=
  ⟨h.installed,h.assetA,h.assetB,h.pool.same (fun _ _ => rfl),
    fun c hc => h.left c hc,fun c hc => h.right c hc,h.valid⟩

theorem Linked.visitA (h : Linked k j z) (v : Token.External.Visit 256 30 k.left f) :
    ∃ out t, run j f = some out ∧ Token.External.Direct 256 k.left z.left t j f out ∧
      Linked k out.pending {z with left := t} := by
  obtain ⟨out,t,exec,step⟩ := v.exec (by decide) h.assetA h.valid.left h.left
  have pool := step.unaffected (asset := 256) (by rw [v.owner]; decide)
  refine ⟨out,t,exec,step,by rw [step.code]; exact h.installed,
    by rw [step.code]; exact h.assetA,by rw [step.code]; exact h.assetB,
    h.pool.same (fun i _ => congrFun pool i),
    ?_,step.keeps (by rw [v.owner]; decide) h.right,h.valid.pool,
    step.asset,h.valid.right,
    Nat.le_trans h.valid.coverA step.covered,h.valid.coverB,h.valid.limit⟩
  rw [←v.owner]; exact step.rep

theorem Linked.visitB (h : Linked k j z) (v : Token.External.Visit 256 40 k.right f) :
    ∃ out t, run j f = some out ∧ Token.External.Direct 256 k.right z.right t j f out ∧
      Linked k out.pending {z with right := t} := by
  obtain ⟨out,t,exec,step⟩ := v.exec (by decide) h.assetB h.valid.right h.right
  have pool := step.unaffected (asset := 256) (by rw [v.owner]; decide)
  refine ⟨out,t,exec,step,by rw [step.code]; exact h.installed,
    by rw [step.code]; exact h.assetA,by rw [step.code]; exact h.assetB,
    h.pool.same (fun i _ => congrFun pool i),
    step.keeps (by rw [v.owner]; decide) h.left,?_,h.valid.pool,h.valid.left,
    step.asset,h.valid.coverA,
    Nat.le_trans h.valid.coverB step.covered,h.valid.limit⟩
  rw [←v.owner]; exact step.rep

end FormalEVM.Liquidity
