import Hence.DSL.Examples.Flash
import Hence.DSL.Pure

namespace Hence.DSL.Examples
open scoped Hence.DSL.Syntax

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

end Hence.DSL.Examples
