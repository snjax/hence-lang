"""Lower collision-free table reads, assignments and debits to full linear-dispatch runtimes."""
from backend.auto import routed_image, argument_screen
from backend.generate import Image as Block, push
from scripts.auto_ast import Image


def emit(script):
    image = Block()
    image.emit(script)
    return image.link()


def operand(value):
    op, index = value
    if op == "sender":
        return b"\x33"
    if op == "arg":
        return push(4 + 32*index) + b"\x35"
    if op in ("addr", "lit"):
        return push(index)
    raise ValueError("unexpected relation operand")


def reservation(pc, cap, denied):
    reserve = (emit("POP 1 1 255 SHL SUB DUP1 SLOAD DUP1") + b"\x6b" + cap.to_bytes(12, "big")
               + b"\x14\x61" + denied.to_bytes(2, "big")
               + emit("JUMPI 1 ADD DUP1 SWAP2 SSTORE DUP1 DUP3 SSTORE"))
    test = emit("1 240 SHL ADD DUP1 SLOAD DUP1 DUP5 ISZERO OR")
    hit = pc + len(test) + 4 + len(reserve)
    return (test + b"\x61" + hit.to_bytes(2, "big") + b"\x57" + reserve
            + emit("DEST SWAP1 POP 1 95 SHL ADD 160 SHL ADD SSTORE"))


def charge(pc, denied, skip_maximum):
    # Keep [current, amount, slot] together. A zero debit on a missing entry
    # safely stores zero in the always-empty sentinel bank, even at capacity.
    fetch = emit("1 240 SHL ADD SLOAD 1 95 SHL ADD 160 SHL ADD SWAP1 DUP2 SLOAD")
    debit = emit("DUP2 DUP2 LT") + b"\x61" + denied.to_bytes(2, "big") + emit("JUMPI SUB SWAP1 SSTORE")
    if not skip_maximum:
        return fetch + debit
    dest = pc + len(fetch) + 7 + len(debit)
    guard = emit("DUP1 NOT ISZERO") + b"\x61" + dest.to_bytes(2, "big") + emit("JUMPI")
    return fetch + guard + debit + emit("DEST")


def compile_ast(data, accesses, cap):
    d = data["ast"]["contract"]
    methods = d["methods"]
    denial = bytes.fromhex("5b5f5fa0") if any(a.value for a in accesses) else b""

    def body(k, denied, reject, start):
        a = accesses[k]
        code = argument_screen(methods[k], reject)
        if a.value:
            code.extend(operand(a.value))
        code.extend(operand(a.left))
        code.extend(operand(a.right))
        if a.value:
            pc = start + len(code)
            code.extend(charge(pc, denied, a.skip_maximum) if a.debit else reservation(pc, cap, denied))
            code.extend(push(1))
        else:
            code.extend(emit("1 240 SHL ADD SLOAD 1 95 SHL ADD 160 SHL ADD SLOAD"))
        return bytes(code) + bytes.fromhex("5f52595ff3")

    code, entries, starts = routed_image(data["selectors"], methods, "linear", denial, body)
    return Image(code, {}, "linear", entries, starts, banks=tuple(d["fields"]))
