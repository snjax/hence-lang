import FormalEVM.DSL.Exchange.Source
import FormalEVM.DSL.Service.Source

namespace FormalEVM.DSL.Exchange.Full

def factoryABI : Interface := {
  functions := [⟨"getExchange",[.address],.address,.view⟩]
}

def peerABI : Interface := {
  functions := [
    ⟨"getEthToTokenOutputPrice",[.uint],.uint,.view⟩,
    ⟨"ethToTokenTransferInput",[.uint,.uint,.address],.uint,.nonpayable⟩,
    ⟨"ethToTokenTransferOutput",[.uint,.uint,.address],.uint,.nonpayable⟩]
}

def imports : Service.Imports :=
  {source := Exchange.raw, base := Exchange.imports,
   interfaces := [("FactoryABI", factoryABI), ("ExchangeABI", peerABI)],
   payable := [("Peer","ethToTokenTransferInput(uint256,uint256,address)"),
               ("Peer","ethToTokenTransferOutput(uint256,uint256,address)")]}

set_option maxRecDepth 120000 in
def raw : List Nat := by_elab
  return Lean.toExpr ((include_str "../../../examples/historical/ExchangeActions.fem").toUTF8.data.toList.map UInt8.toNat)

end FormalEVM.DSL.Exchange.Full
