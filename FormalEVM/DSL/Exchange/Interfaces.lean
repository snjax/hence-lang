import FormalEVM.DSL.Core

/-! Keep external wire types independent of the implementation and its pricing. -/
namespace FormalEVM.DSL.Exchange

def balanceOf : Signature := ⟨"balanceOf",[.address],.uint,.view⟩

namespace Full

def factoryABI : Interface := {
  functions := [⟨"getExchange",[.address],.address,.view⟩]
}

def peerABI : Interface := {
  functions := [
    ⟨"getEthToTokenOutputPrice",[.uint],.uint,.view⟩,
    ⟨"ethToTokenTransferInput",[.uint,.uint,.address],.uint,.nonpayable⟩,
    ⟨"ethToTokenTransferOutput",[.uint,.uint,.address],.uint,.nonpayable⟩]
}

end Full
end FormalEVM.DSL.Exchange
