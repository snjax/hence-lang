"""Bind both LP payouts to the actual continuations and DSL-derived receipts."""
MODULE = "FormalEVM.IR.Auto.ServiceLiquidityPay"


def claim(labels):
    return (f"IR.Auto.ServiceLiquidityPay.Certificate raw DSL.Exchange.Full.imports code "
            f"(IR.GatedBucket.rejectPC plan) {labels['perform']} {labels['transferGas']} "
            f"{labels['refundShares']} {labels['payout']} {labels['issued']} {labels['removed']} "
            f"{labels['done']} {labels['reply']}")


def generate(plan, code, labels):
    """Reuse the verified token subroutine and the LP log layout in this image."""
    return f"""theorem liquidityPay : {claim(labels)} where
  logs := liquidityLogs
  shared := payout.shared
  checked := by native_decide
"""
