import FormalEVM.IR.Auto.Batch.History
import FormalEVM.ThreePool.Creation
import FormalEVM.ThreePool.History

namespace FormalEVM.ThreePool
open DSL.ThreePool IR.Auto.Batch.Timed

theorem certified :
    Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan Events.all methods groups Ready :=
  ⟨constructorVerified, complete, Ready.supplied, Ready.closed,
    (fun bounds => bounds.ready), fun _ _ => rfl⟩

theorem lifetime :
    Lifetime ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds plan methods groups Ready :=
  certified.lifetime

end FormalEVM.ThreePool
