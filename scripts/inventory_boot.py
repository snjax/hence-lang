"""Propose initcode for a parsed inventory. Boot.run checks the actual deployed bytes."""


def push(n: int) -> bytes:
    if type(n) is not int or not 0 <= n < 1 << 256:
        raise ValueError("expected a uint256 literal")
    width = (n.bit_length() + 7) // 8
    return bytes([0x5F + width]) + n.to_bytes(width, "big")


def creation(plan: dict, slots: dict[str, int], runtime: bytes) -> bytes:
    """Skip zero entries and fix up the minimal offset after assembling all stores."""
    if (set(slots) != set(plan["slots"]) or len(set(slots.values())) != len(slots)
            or any(type(x) is not int or not 0 <= x < 256 for x in slots.values())):
        raise ValueError("expected distinct storage indices in [0,255] for all declared slots")
    if len(runtime) > 24576 or runtime[:1] == b"\xef":
        raise ValueError("invalid Cancun runtime")
    prefix = bytearray.fromhex("34 15 60 08 57 5f 5f fd 5b")
    seen = set()
    for name, value in plan["initial"]:
        if name in seen or name not in slots:
            raise ValueError("duplicate or undeclared initializer")
        seen.add(name)
        literal = push(value)
        if value:
            prefix += literal + push(slots[name]) + b"\x55"
    prefix += push(len(runtime)) + b"\x80"
    tail = bytes.fromhex("5f 39 5f f3")
    base = len(prefix) + len(tail)
    offset = base + 2  # assume PUSH1, then widen at the first boundary
    if offset >= 256:
        offset += 1
    code = prefix + push(offset) + tail
    if len(code) != offset or len(code) + len(runtime) > 49152:
        raise ValueError("invalid initcode length")
    return bytes(code) + runtime
