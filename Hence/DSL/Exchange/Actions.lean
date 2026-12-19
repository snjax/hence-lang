import Hence.DSL.Exchange.Interfaces
import Hence.DSL.Exchange.Source
import Hence.DSL.Exchange.ActionTokens

namespace Hence.DSL.Exchange.Full

def imports : Service.Imports :=
  {source := Exchange.raw, base := Exchange.imports,
   interfaces := [("FactoryABI", factoryABI), ("ExchangeABI", peerABI)],
   payable := [("Peer","ethToTokenTransferInput(uint256,uint256,address)"),
               ("Peer","ethToTokenTransferOutput(uint256,uint256,address)")]}

end Hence.DSL.Exchange.Full
