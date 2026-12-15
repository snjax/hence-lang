"""Bind the two purchase receipts, release and replies to a DSL and runtime."""
MODULE = "FormalEVM.IR.Auto.ServiceCompletion"


def claim(labels):
    return (f"IR.Auto.ServiceCompletion.Certificate raw DSL.Exchange.Full.imports code "
            f"{labels['tokenPaid']} {labels['ethPaid']} {labels['done']} {labels['reply']}")


def generate(plan, code, labels):
    """Lean obtains the event shape from the source independently of the plan."""
    return f"""theorem completion : {claim(labels)} where
  actual := by native_decide
"""
