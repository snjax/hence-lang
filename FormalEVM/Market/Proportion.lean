import FormalEVM.Exchange.Proportion
import FormalEVM.Market.Code

namespace FormalEVM.Market
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

theorem proportionChecked : Exchange.Proportion.check code 1329 63 = true := by decide +kernel

end FormalEVM.Market
