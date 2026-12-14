import FormalEVM.DSL.Examples.Flash
import FormalEVM.DSL.Pure

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

interface RepaymentABI {
  repay(uint256): bool
}

/- The two successful reentrant repayments are observable effects.
    The runtime additionally probes feesPaid. The trace proof separately
    requires rejection of this read with no change to the ledger. -/
contract FlashClient {
  endpoint Lender using RepaymentABI certified Flash
  links { lender: Lender }

  external onFlash(amount: Nat, premium: Nat) {
    require msg.sender == lender
    require call lender.repay(amount)
    require call lender.repay(premium)
    return true
  }
}

link FlashClient nonzero outsideCancunPrecompiles { lender := 256 }

end FormalEVM.DSL.Examples
