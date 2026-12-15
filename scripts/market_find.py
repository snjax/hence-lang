"""Generate the certificate for a factory lookup and its two route continuations."""
MODULE = "FormalEVM.IR.Auto.ServiceFind"


def claim(labels):
    return (f"IR.Auto.ServiceFind.Certificate code (IR.GatedBucket.rejectPC plan) "
            f"{labels['find']} {labels['factoryGas']} {labels['routeInput']} {labels['routeOutput']}")


def generate(plan, code, labels):
    """Bind the lookup and reply guard to the same runtime and gate as dispatch."""
    return f"""theorem factoryLookup : {claim(labels)} where
  gate := IR.GatedBucket.installed dispatch.checked
  actual := by native_decide
"""
