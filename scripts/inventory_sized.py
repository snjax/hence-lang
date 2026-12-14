"""Propose a short-jump ABI router. All safety and byte checks live in Lean."""
import inventory_complement
import inventory_derived
from inventory_boot import push


def runtime(plan):
    methods = {m["name"]: m for m in plan["methods"]}
    order = plan["order"]
    if sorted(order) != sorted(methods):
        raise ValueError("Expected each method exactly once")
    moves = [methods[k] for k in order if methods[k]["op"] == "move"]
    reads = [methods[k] for k in order if methods[k]["op"] == "read"]
    if not reads or any(m["selector"] % 256 == 0 for m in reads):
        raise ValueError("Short router requires reads and nonzero final bytes for read selectors")
    rows = moves + reads
    plan["order"] = [m["name"] for m in rows]
    read_pc = 16 + 10 * len(moves)
    last = read_pc + 1 + 10 * len(reads)
    offsets = {reads[-1]["name"]: last}

    def body(m, fail):
        if "kept" in plan:
            return inventory_complement.body(plan, plan["kept"], m, fail)
        if "derived" in plan and plan["derived"] in (m["src"], m.get("dst")):
            return inventory_derived.body(plan, m, fail)
        src = push(plan["layout"][m["src"]])
        if m["op"] == "read":
            return src + bytes.fromhex("545f5260205ff3")
        dst = push(plan["layout"][m["dst"]])
        return (bytes.fromhex("600435") + src + bytes.fromhex("54818110") +
                branch(fail) + bytes.fromhex("819003") + src + b"\x55" +
                dst + b"\x54\x01" + dst + b"\x55\x00")

    def branch(pc):
        if not 0 <= pc <= 255:
            raise ValueError("Target too large for PUSH1")
        return bytes([0x60, pc, 0x57])

    bodies = bytearray(body(reads[-1], 0))
    fail = last + len(bodies)
    bodies += bytes.fromhex("5b5f5ffd")
    for m in rows[:-1]:
        offsets[m["name"]] = last + len(bodies) + 1
        bodies += b"\x5b" + body(m, fail)

    head = bytearray(b"\x34" + branch(fail) + bytes.fromhex("5f3560e01c60243610") + branch(read_pc))
    for idx, m in enumerate(rows):
        if idx == len(moves):
            head += b"\x5b"
        head += b"\x80\x63" + m["selector"].to_bytes(4, "big")
        if idx + 1 == len(rows):
            head += b"\x18" + branch(fail)
        else:
            head += b"\x14" + branch(offsets[m["name"]] - 1)
    if len(head) != last or len(head) + len(bodies) > 24576:
        raise ValueError("Invalid code layout")
    return bytes(head + bodies), offsets, fail
