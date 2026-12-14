import FormalEVM.Market.Code
import FormalEVM.World.Send

namespace FormalEVM.Market.Send
open World.Execution
set_option maxRecDepth 48000
set_option maxHeartbeats 1500000

theorem withdraw : Send.Guard code 1896 63 := by
  constructor <;> first | rfl | rw [destinations]; decide

theorem refund : Send.Guard code 2348 63 := by
  constructor <;> first | rfl | rw [destinations]; decide

theorem payment : Send.Guard code 2540 63 := by
  constructor <;> first | rfl | rw [destinations]; decide

end FormalEVM.Market.Send
