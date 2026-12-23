import Hence.Market.Layout
import Hence.Market.Code
import Hence.World.Send

namespace Hence.Market.Send
open World.Execution
set_option maxRecDepth 48000
set_option maxHeartbeats 1500000

theorem withdraw : Send.Guard code 1896 63 := by
  constructor <;> first | rfl | rw [destinations]; decide

theorem refund : Send.Guard code 2348 63 := by
  constructor <;> first | rfl | rw [destinations]; decide

theorem payment : Send.Guard code Layout.sendEth 63 := by
  constructor <;> first | rfl | rw [destinations]; decide

end Hence.Market.Send
