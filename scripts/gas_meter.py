"""Transaction charges outside the EVM frame."""


def intrinsic(data: bytes) -> int:
    """Cancun call without an access list. Deployment has additional charges."""
    zero = data.count(b"\0")
    return 21_000 + 4 * zero + 16 * (len(data) - zero)
