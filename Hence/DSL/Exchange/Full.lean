import Hence.DSL.Exchange.Program

/-! Check the entire source in parallel with replay blocks using the quoted
    program. Both branches remain mandatory dependencies of Market.Replay. -/
namespace Hence.DSL.Exchange.Full

set_option maxRecDepth 120000
set_option maxHeartbeats 256000000

theorem translated : Service.Translation raw imports program :=
  Service.Translation.staged Exchange.expanded lexed size (by decide +kernel)

end Hence.DSL.Exchange.Full
