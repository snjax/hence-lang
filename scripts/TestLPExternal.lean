import FormalEVM.CurveLP.External
import FormalEVM.DSL.ThreePool.Assets

namespace TestLPExternal
open FormalEVM DSL.ThreePool IR.Auto.Batch DSL.Fixed World.Execution
open CurveLP.External

-- Same headers as the requests emitted by the pool, also reusable by subset.
example : profile.Effects [Assets.totalSupply, Assets.issue, Assets.redeem] :=
  effects (by decide +kernel)
example : profile.Effects [Assets.redeem, Assets.issue, Assets.redeem] :=
  effects (by decide +kernel)

example : supports [Assets.issue, Assets.transfer] = false := by decide +kernel
example : supports [{Assets.issue with «view» := true}] = false := by decide +kernel
example : supports [{Assets.totalSupply with outputs := [.scalar .bool]}] = false := by decide +kernel
example : supports [{Assets.redeem with inputs := [.scalar .uint,.scalar .address]}] = false :=
  by decide +kernel
example : (Leaf.header? (CurveLP.method .name)).isNone := by decide +kernel
example : Assets.issue.accepts [2^160, 1] = false := by decide +kernel

-- Identify an actual nested observation, using the published program and
-- concrete image rather than copies of the peer's ABI or formula.
example {images caller j f o s live} {req : Request}
    (used : req.method ∈ [Assets.totalSupply, Assets.issue, Assets.redeem])
    (child : IR.Auto.FrameProof.Remote.Child images caller req j f)
    (native : World.Calls.precompile f.codeAt = false) (image : images f.codeAt = CurveLP.code)
    (valid : req.method.accepts req.args = true) (pre : DSL.CurveLP.Valid s)
    (rep : CurveLP.Represents live (project j f.owner) s)
    (ran : run j f = some o) (ok : o.exit.success = true) :
    ∃ x trace t, DSL.CurveLP.contract.admits req.method.name
      {sender := caller.val, args := req.args, read := s, static := f.readOnly} [] ⟨.success x,trace⟩ t ∧
      x < EVM.modulus ∧ o.exit = .returned (EVM.write 32 x) ∧
      (DSL.CurveLP.Valid t ∧ CurveLP.Represents live (project o.pending f.owner) t) ∧
      LP.Emitted (context j f) (project j f.owner) trace (project o.pending f.owner).logs :=
  (effects (methods := [Assets.totalSupply,Assets.issue,Assets.redeem]) (by decide +kernel)).success
    (scope := live) (s := s) used child native image valid ⟨pre,rep⟩ ran ok

end TestLPExternal
