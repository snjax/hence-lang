"""Propose bodies for a two-field scheme storing only one balance at slot 0."""
from inventory_boot import creation as assemble
from inventory_boot import push


def _pair(plan, kept):
    if len(set(plan["slots"])) != 2 or len(plan["slots"]) != 2 or kept not in plan["slots"]:
        raise ValueError("Complement requires two distinct fields and a stored field name")


def body(plan: dict, kept: str, m: dict, fail: int) -> bytes:
    """Enter with the selector only, after the caller has checked the ABI gate."""
    _pair(plan, kept)
    if m["src"] not in plan["slots"]:
        raise ValueError("Undeclared source")
    other = m["src"] != kept
    project = push(plan["total"]) + b"\x03" if other else b""
    if m["op"] == "read":
        return bytes.fromhex("5f 54") + project + bytes.fromhex("5f 52 60 20 5f f3")
    if (m["op"] != "move" or m["dst"] == m["src"] or m["dst"] not in plan["slots"]
            or not 0 <= fail < 256):
        raise ValueError("Invalid complementary transfer or out-of-range PUSH1 target")
    # The projected copy is used only to check n <= src. The original physical
    # balance is still on the stack for the single SSTORE, in either direction.
    return (bytes.fromhex("60 04 35 5f 54 81 81") + project +
            bytes([0x10, 0x60, fail, 0x57, 0x01 if other else 0x03, 0x5f, 0x55, 0x00]))


def creation(plan: dict, kept: str, runtime: bytes) -> bytes:
    _pair(plan, kept)
    initial = dict(plan["initial"]).get(kept, 0)
    return assemble({"slots": [kept], "initial": [[kept, initial]]}, {kept: 0}, runtime)
