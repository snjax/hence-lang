import Hence.IR.Auto.ServiceCollector
import Hence.IR.Auto.ServicePayEth
import Hence.IR.Auto.ServicePeerPayment

namespace Hence.IR.Auto.ServiceCharge
open EVM

variable {code : Bytes} {reject collect perform gas : Nat}

theorem certify {queryAt exit locks sites out sendEth paid}
    (h : ServicePayEth.Certificate code queryAt reject exit locks sites out perform gas
      sendEth collect paid) : Certificate code reject collect perform gas :=
  ⟨(Bool.and_eq_true_iff.mp h.checked).2,h.shared⟩

end Hence.IR.Auto.ServiceCharge
