import Hence.DSL.Service.Quote
import Hence.DSL.Exchange.Actions

namespace Hence.DSL.Exchange.Full

set_option maxRecDepth 120000
set_option maxHeartbeats 256000000

def program : Service.Program := by_elab
  Service.quoteExtension ``Exchange.program raw imports

theorem base : program.base = Exchange.program := rfl

theorem valid : program.valid = true := by decide +kernel

end Hence.DSL.Exchange.Full
