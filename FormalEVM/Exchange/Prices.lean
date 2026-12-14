import FormalEVM.Exchange.Price
import FormalEVM.Exchange.Code

namespace FormalEVM.Exchange
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

theorem priceInputChecked : Exchange.Price.check code 952 48 299 .input = true := by decide +kernel
theorem priceOutputChecked : Exchange.Price.check code 994 48 299 .output = true := by decide +kernel

end FormalEVM.Exchange
