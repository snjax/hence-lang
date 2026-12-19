import Hence.Exchange.Proportion
import Hence.Market.Code

namespace Hence.Market
open Hence
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

theorem proportionChecked : Exchange.Proportion.check code 1329 63 = true := by decide +kernel

end Hence.Market
