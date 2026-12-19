import Hence.Exchange.Price
import Hence.Market.Code

namespace Hence.Market
open Hence
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

theorem priceInputChecked : Exchange.Price.check code 1242 63 1239 .input = true := by decide +kernel
theorem priceOutputChecked : Exchange.Price.check code 1284 63 1239 .output = true := by decide +kernel

end Hence.Market
