import FormalEVM.DSL.Exchange.Interfaces
import FormalEVM.DSL.Exchange.Source
import FormalEVM.DSL.Exchange.ActionTokens

namespace FormalEVM.DSL.Exchange.Full

def imports : Service.Imports :=
  {source := Exchange.raw, base := Exchange.imports,
   interfaces := [("FactoryABI", factoryABI), ("ExchangeABI", peerABI)],
   payable := [("Peer","ethToTokenTransferInput(uint256,uint256,address)"),
               ("Peer","ethToTokenTransferOutput(uint256,uint256,address)")]}

end FormalEVM.DSL.Exchange.Full
