import FormalEVM.ThreePool.Math.Ramp
import FormalEVM.ThreePool.Math
import FormalEVM.ThreePool.Code

namespace FormalEVM.ThreePool
open FormalEVM.ThreePool.Math
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

theorem checkInv : checkD code 7941 7974 56 = true := by decide +kernel
theorem checkOut : checkY code 8299 56 = true := by decide +kernel

theorem checkTime :
    checkRamp code 7296 7312 7360 reject = true := by decide +kernel

end FormalEVM.ThreePool
