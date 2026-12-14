"""Untrusted proposals for reconstructing a field from the conserved total."""
from inventory_boot import creation as boot, push


def creation(plan, runtime):
    layout = plan["layout"]
    fields = [s for s in plan["slots"] if s != plan["derived"]]
    stored = dict(plan, slots=fields, initial=[p for p in plan["initial"] if p[0] in layout])
    return boot(stored, layout, runtime)


def body(plan, method, fail):
    hidden = plan["derived"]
    slots = plan["layout"]
    fields = [s for s in plan["slots"] if s != hidden]

    def subtract_rest(first):
        extra = b"".join(push(slots[s]) + b"\x54\x01" for s in fields if s != first)
        return extra + push(plan["total"]) + b"\x03"

    if method["op"] == "read":
        first = fields[0] if fields else None
        start = push(slots[first]) + b"\x54" if fields else push(0)
        return start + subtract_rest(first) + bytes.fromhex("5f5260205ff3")
    credit = method["src"] == hidden
    first = method["dst"] if credit else method["src"]
    key = push(slots[first])
    # Reuse the first SLOAD across the funding check and the update.
    projection = subtract_rest(first) if credit else b""
    return (bytes.fromhex("600435") + key + bytes.fromhex("548181") + projection +
            bytes([0x10, 0x60, fail, 0x57, 0x01 if credit else 0x03]) + key + b"\x55\x00")
