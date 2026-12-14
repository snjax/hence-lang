import FormalEVM.DSL.Service.Quote
import FormalEVM.DSL.Exchange.Actions

namespace FormalEVM.DSL.Exchange.Full

set_option maxRecDepth 120000
set_option maxHeartbeats 256000000

def program : Service.Program := by_elab
  Service.quoteExtension ``Exchange.program raw imports

theorem base : program.base = Exchange.program := rfl

theorem valid : program.valid = true := by decide +kernel

theorem translated : Service.Translation raw imports program := ⟨by decide +kernel⟩

end FormalEVM.DSL.Exchange.Full
