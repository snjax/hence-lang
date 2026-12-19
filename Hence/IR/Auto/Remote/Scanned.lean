import Hence.IR.Auto.Remote.Catalog
import Hence.World.CodeLocal

namespace Hence.IR.Auto.FrameProof.Remote

/-- An all-input peer certificate obtained from the runtime bytes alone.
    The peer may branch, loop, exhaust gas, revert or return arbitrary data.
    Its ABI behavior, state transitions and gas costs need separate evidence. -/
theorem TotalImage.scanned {code : EVM.Bytes}
    (ok : World.Execution.Coverage.localOnly code = true) : TotalImage code := by
  intro images a native installed j f same atCode _ _
  apply World.Execution.Coverage.local_total ok
  · rw [same,atCode,installed]
  · rw [atCode,native]

end Hence.IR.Auto.FrameProof.Remote
