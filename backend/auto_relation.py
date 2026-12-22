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


def charge(pc, denied, skip_maximum, *, join=False):
    # Keep [current, amount, slot] together. A zero debit on a missing entry
    # safely stores zero in the always-empty sentinel bank, even at capacity.
    fetch = emit("1 240 SHL ADD SLOAD 1 95 SHL ADD 160 SHL ADD SWAP1 DUP2 SLOAD")
    # Keep the same stack height on either path into the shared continuation.
    write = "DUP2 DUP2 SUB DUP4 SSTORE" if join and skip_maximum else "SUB SWAP1 SSTORE"
    debit = emit("DUP2 DUP2 LT") + b"\x61" + denied.to_bytes(2, "big") + emit("JUMPI " + write)
    if not skip_maximum:
        return fetch + debit
    dest = pc + len(fetch) + 7 + len(debit)
    guard = emit("DUP1 NOT ISZERO") + b"\x61" + dest.to_bytes(2, "big") + emit("JUMPI")
    return fetch + guard + debit + emit("DEST")


def compile_ast(data, accesses, cap, *, pinned=None, methods=None):
    d = data["ast"]["contract"]
    mixed = methods is not None
    answer = bytes.fromhex("5f52595ff3")

    def preface(k, start, denied):
        a = accesses[k]
        if a is None:
            return b"", False
        code = b"".join(operand(term) for term in (a.value, a.left, a.right) if term is not None)
        if a.value is None:
            return code + emit("1 240 SHL ADD SLOAD 1 95 SHL ADD 160 SHL ADD SLOAD") + answer, True
        pc = start + len(code)
        code += charge(pc, denied, a.skip_maximum, join=mixed) if a.debit else reservation(pc, cap, denied)
        return (code, False) if mixed else (code + push(1) + answer, True)

    if mixed:
        from backend.auto import compile_ast as lower
        subset = dict(data, ast=dict(data["ast"], contract=dict(d, methods=methods)))
        return lower(subset, router="linear", preface=preface, pinned=pinned)
    methods = d["methods"]
    denial = bytes.fromhex("5b5f5fa0") if any(a.value for a in accesses) else b""

    def body(k, denied, reject, start):
        screen = argument_screen(methods[k], reject)
        return bytes(screen) + preface(k, start + len(screen), denied)[0]

    code, entries, starts = routed_image(data["selectors"], methods, "linear", denial, body)
    return Image(code, {}, "linear", entries, starts, banks=tuple(d["fields"]))
