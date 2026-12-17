import FormalEVM.Exchange.WireTable
import FormalEVM.DSL.Exchange.Source

namespace FormalEVM.Exchange
open EVM IR
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

def method (m : Method) :=
  DSL.Exchange.program.contract.methods[index m]'(by cases m <;> decide +kernel)

theorem complete : rows.map method = DSL.Exchange.program.contract.methods := by rfl

def router : StaticABI.Table Method code :=
  routerFor method (by intro m; cases m <;> rfl)

theorem selectors (m : Method) :
    methodID (method m).toSignature.canonical = (entry m).tag := router.selectors m

end FormalEVM.Exchange
