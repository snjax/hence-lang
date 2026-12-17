import FormalEVM.IR.Auto.ServicePriceLimits
import FormalEVM.IR.Auto.ServiceEther

namespace FormalEVM.IR.Auto.ServicePayEth
open EVM

structure Certificate (code : Bytes) (queryAt reject exit : Nat)
    (locks : ServiceReserve.Sites) (sites : ServicePriceInputs.Sites) (out : ServicePriceLimits.Targets)
    (perform gas sendEth collect ethPaid : Nat) : Prop
    extends Block code reject out.payEth perform gas sendEth collect ethPaid where
  limits : ServicePriceLimits.Certificate code queryAt reject exit locks sites out

end FormalEVM.IR.Auto.ServicePayEth
