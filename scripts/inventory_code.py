"""Propose a concrete order, layout and code for a parsed Inventory. No proof inputs are trusted."""
from collections import Counter


def word(n, width):
    return n.to_bytes(width, "big")


def runtime(plan, *, order=None):
    methods = plan["methods"]
    names = [m["name"] for m in methods]
    if order is None:
        order = names
    if Counter(order) != Counter(names) or len(names) != len(set(names)):
        raise ValueError("Expected a permutation of distinct method names")
    rows = {m["name"]: m for m in methods}
    slots = plan["layout"]
    reject_pc = 5 + 11 * len(order)
    if reject_pc >= 24576:
        raise ValueError("Router exceeds deployed size limit")
    fail = b"\x61" + word(reject_pc, 2) + b"\x57"
    header = bytearray.fromhex("5f3560e01c")
    body = bytearray.fromhex("5b5f5ffd")
    offsets = {}
    for name in order:
        m = rows[name]
        target = reject_pc + len(body)
        offsets[name] = target
        header += b"\x80\x63" + word(m["selector"], 4) + b"\x14\x61" + word(target, 2) + b"\x57"
        read = m["op"] == "read"
        body += bytes([0x5b, 0x60, 4 if read else 36, 0x36, 0x10, 0x34, 0x17]) + fail
        src = bytes([0x60, slots[m["src"]]])
        if read:
            body += src + bytes.fromhex("545f5260205ff3")
        elif m["op"] == "move":
            dst = bytes([0x60, slots[m["dst"]]])
            body += bytes.fromhex("600435") + src + bytes.fromhex("54818110") + fail
            body += bytes.fromhex("819003") + src + b"\x55" + dst + b"\x54\x01" + dst + b"\x55\x00"
        else:
            raise ValueError("Unsupported operation")
    code = bytes(header + body)
    if len(code) > 24576:
        raise ValueError("Runtime exceeds deployed size limit")
    return code, offsets, reject_pc
