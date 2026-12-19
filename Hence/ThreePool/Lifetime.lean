import Hence.IR.Auto.Batch.History
import Hence.ThreePool.Creation
import Hence.ThreePool.History

namespace Hence.ThreePool
open DSL.ThreePool IR.Auto.Batch.Timed

theorem certified :
    Certified ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds
      plan Events.all methods groups Ready :=
  ⟨constructorVerified, complete, Ready.supplied, Ready.closed,
    (fun bounds => bounds.ready), fun _ _ => rfl⟩

theorem lifetime :
    Lifetime ThreePool.init code creationPlan DSL.ThreePool.init storage Bounds plan methods groups Ready :=
  certified.lifetime

end Hence.ThreePool
