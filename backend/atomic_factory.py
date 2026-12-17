"""Untrusted Cancun linker for a factory with one immutable exchange template.

The caller must certify the supplied initcode and its setup(address) path,
including absence of callbacks during both phases. An arbitrary child that
returns success without initializing itself is not a valid template.
"""

from scripts.inventory_boot import creation
from .generate import Image


def build(child_init: bytes) -> tuple[bytes, bytes]:
    """Return factory (creation, runtime). Only the ABI address comes from calldata."""
    if type(child_init) is not bytes or not 0 < len(child_init) <= 24576:
        raise ValueError("expected nonempty child initcode fitting in the factory runtime")

    code = Image()
    emit = code.emit
    # Both entry points take one canonical address. Ignore trailing calldata.
    emit("4 LOAD DUP1 160 SHR 36 SIZE LT OR VALUE OR @reject JUMPI")
    emit("0 LOAD 224 SHR DUP1 0x06f2bf62 EQ @lookup JUMPI")  # getExchange(address)
    emit("0x1648f38e XOR DUP2 ISZERO OR @reject JUMPI")  # createExchange(address)
    emit("DUP1 SLOAD @reject JUMPI")

    # The template occupies the entire unreachable suffix. Keep token on stack.
    emit(f"{len(child_init)} DUP1 @template 0 CODECOPY 0 0")
    code.source.append(b"\xf0")  # CREATE
    emit("DUP1 ISZERO @reject JUMPI DUP1")
    code.source.append(b"\x3b")  # EXTCODESIZE
    emit("ISZERO @reject JUMPI")

    # [exchange, token]. Overwrite the copied initcode with setup(token) at [28,64).
    emit("0x66d38203 0 STORE DUP2 32 STORE")
    emit("0 0 36 28 0 DUP6 GAS CALL ISZERO RETURNDATASIZE OR @reject JUMPI")
    emit("DUP1 SWAP2 SSTORE")
    emit("reply: DEST 0 STORE 32 0 RETURN")
    emit("lookup: DEST POP SLOAD @reply JUMP")
    emit("reject: DEST 0 0 REVERT template:")
    code.source.append(child_init)
    runtime = code.link()
    return creation({"slots": [], "initial": []}, {}, runtime), runtime
