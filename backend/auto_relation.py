"""Lower collision-free table reads and assignments to full linear-dispatch runtimes."""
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
            code.extend(reservation(start + len(code), cap, denied))
            code.extend(push(1))
        else:
            code.extend(emit("1 240 SHL ADD SLOAD 1 95 SHL ADD 160 SHL ADD SLOAD"))
        return bytes(code) + bytes.fromhex("5f52595ff3")

    code, entries, starts = routed_image(data["selectors"], methods, "linear", denial, body)
    return Image(code, {}, "linear", entries, starts, banks=tuple(d["fields"]))
