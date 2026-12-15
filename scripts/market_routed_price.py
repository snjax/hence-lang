"""Replay reserve-to-price handoffs using the certified quote kernels."""

MODULE = "FormalEVM.IR.Auto.ServiceRoutedPrice"


def params(labels):
    return f"{labels['riReserve']} {labels['roReserve']} {labels['riPrice']} {labels['roPrice']}"


def claim(labels):
    return (f"IR.Auto.ServiceRoutedPrice.Certificate code (IR.GatedBucket.rejectPC plan) "
            f"{labels['priceExit']} {params(labels)}")


def generate(plan, code, labels):
    """Append after market_quotes.generate. Entries must match actual quote routes."""
    return f"""theorem routedPrice : {claim(labels)} :=
  IR.Auto.ServiceRoutedPrice.certify prices (inputEntry := {labels['priceInput']})
    (outputEntry := {labels['priceOutput']}) (by native_decide)
"""
