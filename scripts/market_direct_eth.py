"""Link the direct ETH send and token charge to the purchase receipt."""
MODULE = "FormalEVM.IR.Auto.ServiceDirectEth"


def claim(labels):
    return (f"IR.Auto.ServiceDirectEth.Certificate raw DSL.Exchange.Full.imports code "
            f"{labels['query']} (IR.GatedBucket.rejectPC plan) {labels['priceExit']} locks priceSites "
            f"⟨{labels['payToken']}, {labels['payEth']}, {labels['refundExcess']}, directRules⟩ "
            f"{labels['perform']} {labels['transferGas']} {labels['sendEth']} {labels['collect']} "
            f"{labels['ethPaid']} {labels['tokenPaid']} {labels['done']} {labels['reply']}")


def generate(plan, code, labels):
    """Append after market_pay_eth and market_completion for the same image."""
    return f"""theorem directEth : {claim(labels)} :=
  ⟨payEth, IR.Auto.ServiceCharge.certify payEth, completion⟩
"""
