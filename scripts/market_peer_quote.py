"""Link the checked external quote to the runtime's shared balance query."""

MODULE = "FormalEVM.IR.Auto.ServicePeerQuote"


def claim(labels):
    return (f"IR.Auto.ServicePeerQuote.Certificate code {labels['query']} "
            f"(IR.GatedBucket.rejectPC plan) {labels['routeOutputPricing']} "
            f"{labels['peerQuote']} {labels['roReserve']}")


def generate(plan, code, labels):
    """Append after market_quotes.generate. Lean checks all four linked PCs,
    including both the saved return label and the target on the actual jump.
    """
    return f"""theorem peerQuote : {claim(labels)} :=
  IR.Auto.ServicePeerQuote.certify prices (by native_decide)
"""
