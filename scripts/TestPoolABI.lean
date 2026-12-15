import FormalEVM.Examples.ThreePoolRouter
import FormalEVM.ThreePool.Selectors

/- Historical fidelity is checked only for this fixture. Verification of
   other deployments must derive every selector from the selected DSL. -/
namespace FormalEVM.ThreePool
open DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 3600000

example : DSL.ThreePool.abi.methods.map Header.canonical =
    Examples.ThreePoolRouter.signatures := by decide +kernel

example : tags = Examples.ThreePoolRouter.plan.methods.map IR.Bucket.Method.tag := by
  decide +kernel

end FormalEVM.ThreePool
