"""Transaction charges outside the EVM frame."""


def access_list(entries):
    """Parse the RPC access list without coalescing repeated addresses or keys."""
    def fixed(value, size):
        if (not isinstance(value, str) or len(value) != size * 2 + 2 or
                not value.startswith("0x") or not all(c in "0123456789abcdefABCDEF" for c in value[2:])):
            raise ValueError(f"expected {size}-byte hexadecimal access item")
        return int(value, 16)

    if not isinstance(entries, list):
        raise ValueError("expected an access list")
    pairs = []
    for item in entries:
        if (not isinstance(item, dict) or set(item) != {"address", "storageKeys"} or
                not isinstance(item["storageKeys"], list)):
            raise ValueError("invalid access list entry")
        pairs.append((fixed(item["address"], 20), [fixed(key, 32) for key in item["storageKeys"]]))
    return pairs


def access_fee(pairs):
    return sum(2400 + 1900 * len(keys) for _, keys in pairs)


def intrinsic(data: bytes) -> int:
    """Cancun call without an access list. Deployment has additional charges."""
    zero = data.count(b"\0")
    return 21_000 + 4 * zero + 16 * (len(data) - zero)
