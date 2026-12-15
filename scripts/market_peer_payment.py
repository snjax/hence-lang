"""Link both collected-token routes to a checked payment and ETH settlement."""

MODULE = "FormalEVM.IR.Auto.ServicePeerPayment"


def sites(labels):
    return (f"⟨{labels['riCollected']}, {labels['peerInput']}⟩ "
            f"⟨{labels['roCollected']}, {labels['peerOutput']}⟩")


def claim(labels):
    return ("IR.Auto.ServicePeerPayment.Certificate code (IR.GatedBucket.rejectPC plan) "
            f"{labels['ethPaid']} {sites(labels)}")


def generate(plan, code, labels):
    """Append after prices. The checker verifies both saved entries, CALL
    positions and continuation jumps, including the actual ethPaid PC.
    """
    return f"""theorem peerPayment : {claim(labels)} :=
  IR.Auto.ServicePeerPayment.certify prices (by native_decide)
"""
