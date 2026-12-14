import FormalEVM.IR.Checked.Cursor
import FormalEVM.ThreePool.Math.Ramp
import FormalEVM.ThreePool.Math
import FormalEVM.ThreePool.Code

namespace FormalEVM.ThreePool
open FormalEVM.ThreePool.Math
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

theorem checkInv : checkD code 7910 7943 56 = true := by
  verify_regions destinations from regionStart using checkD, initD, loop, advance
theorem checkOut : checkY code 8268 56 = true := by
  verify_regions destinations from regionStart using checkY, loop, advance

theorem checkTime :
    checkRamp code 7265 7281 7329 reject = true := by
  verify_regions destinations from regionStart using
    checkRamp, Ramp.liveCheck, IR.Checked.label, IR.Checked.fork, IR.Checked.finish

end FormalEVM.ThreePool
