"""Propose constructor bytes for Inventory or Auto. Lean checks all proposals."""


def push(n: int) -> bytes:
    if type(n) is not int or not 0 <= n < 1 << 256:
        raise ValueError("expected a uint256 literal")
    width = (n.bit_length() + 7) // 8
    return bytes([0x5F + width]) + n.to_bytes(width, "big")


def creation(plan: dict, slots: dict[str, int], runtime: bytes, *, reject: int | None = None) -> bytes:
    """Skip zero entries and emit minimal-width offsets.

    Pass the PC of a checked runtime revert to share it with the constructor.
    Without one, keep the original self-contained Inventory prologue.
    """
    if (set(slots) != set(plan["slots"]) or len(set(slots.values())) != len(slots)
            or any(type(x) is not int or not 0 <= x < 256 for x in slots.values())):
        raise ValueError("expected distinct storage indices in [0,255] for all declared slots")
    if len(runtime) > 24576 or runtime[:1] == b"\xef":
        raise ValueError("invalid Cancun runtime")
    if reject is not None and (type(reject) is not int or reject < 0
                               or runtime[reject:reject+4] != bytes.fromhex("5b 5f 5f fd")):
        raise ValueError("expected the PC of an empty revert arm")
    body = bytearray()
    seen = set()
    for name in plan.get("callers", ()):
        if name in seen or name not in slots:
            raise ValueError("duplicate or undeclared creator field")
        seen.add(name)
        body += b"\x33" + push(slots[name]) + b"\x55"
    for name, value in plan["initial"]:
        if name in seen or name not in slots:
            raise ValueError("duplicate or undeclared initializer")
        seen.add(name)
        literal = push(value)
        if value:
            body += literal + push(slots[name]) + b"\x55"
    for bank, value in plan.get("endowed", ()):
        if not 1 <= bank <= 255 or bank in seen or not value:
            raise ValueError("expected a distinct field tag and a positive creator balance")
        seen.add(bank)
        body += push(value) + push(bank) + bytes.fromhex("60 a0 1b 33 01 55")
    body += push(len(runtime)) + b"\x80"
    tail = bytes.fromhex("5f 39 5f f3")
    # A wider jump may also widen the copy offset. Each threshold is crossed once.
    width = 9 if reject is None else 4
    while True:
        offset = width + len(body) + len(tail) + 2
        if offset >= 256:
            offset += 1
        if reject is None:
            head = bytes.fromhex("34 15 60 08 57 5f 5f fd 5b")
        else:
            head = b"\x34" + push(offset + reject) + b"\x57"
        if len(head) == width:
            break
        width = len(head)
    code = head + body + push(offset) + tail
    if len(code) != offset or len(code) + len(runtime) > 49152:
        raise ValueError("invalid initcode length")
    return code + runtime
