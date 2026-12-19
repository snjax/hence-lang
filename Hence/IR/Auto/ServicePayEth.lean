import Hence.IR.Auto.ServicePriceLimits
import Hence.IR.Auto.ServiceEther

namespace Hence.IR.Auto.ServicePayEth
open EVM

structure Certificate (code : Bytes) (queryAt reject exit : Nat)
    (locks : ServiceReserve.Sites) (sites : ServicePriceInputs.Sites) (out : ServicePriceLimits.Targets)
    (perform gas sendEth collect ethPaid : Nat) : Prop
    extends Block code reject out.payEth perform gas sendEth collect ethPaid where
  limits : ServicePriceLimits.Certificate code queryAt reject exit locks sites out

end Hence.IR.Auto.ServicePayEth
