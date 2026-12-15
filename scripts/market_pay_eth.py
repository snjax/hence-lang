"""Check the ETH payout, success continuation and token collection in one image."""
MODULE = "FormalEVM.IR.Auto.ServicePayEth"


def claim(labels):
    return (f"IR.Auto.ServicePayEth.Certificate code {labels['query']} "
            f"(IR.GatedBucket.rejectPC plan) {labels['priceExit']} locks priceSites "
            f"⟨{labels['payToken']}, {labels['payEth']}, {labels['refundExcess']}, directRules⟩ "
            f"{labels['perform']} {labels['transferGas']} {labels['sendEth']} "
            f"{labels['collect']} {labels['ethPaid']}")


def generate(plan, code, labels):
    """Reuse the common ERC20 CALL proof emitted by market_payout.generate."""
    return f"""theorem payEth : {claim(labels)} where
  limits := priceLimits
  shared := payout.shared
  checked := by native_decide
"""
