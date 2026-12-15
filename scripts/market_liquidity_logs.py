"""Certify the LP receipts and returns against the supplied DSL and deployed bytes."""
MODULE = "FormalEVM.IR.Auto.ServiceLiquidityLogs"


def claim(labels):
    return (f"IR.Auto.ServiceLiquidityLogs.Certificate raw DSL.Exchange.Full.imports code "
            f"{labels['issued']} {labels['removed']} {labels['done']} {labels['reply']}")


def generate(plan, code, labels):
    """The certificate checker recovers the event declarations independently."""
    return f"""theorem liquidityLogs : {claim(labels)} where
  actual := by native_decide
"""
