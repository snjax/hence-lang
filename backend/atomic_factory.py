"""Untrusted Cancun linker for a factory with one immutable exchange template.

The caller must certify the supplied initcode and its chosen setup path,
including absence of callbacks during both phases. An arbitrary child that
returns success without initializing itself is not a valid template.
"""

from functools import lru_cache
import json
import re
import subprocess

from scripts import lake_build
from scripts.inventory_boot import creation
from .generate import Image, jumpdests


@lru_cache(maxsize=32)
def _selectors(lookup, create, setup):
    # Keep the original offline linker available without a Lake build.
    if (lookup, create, setup) == ("getExchange", "createExchange", "setup"):
        return 0x06f2bf62, 0x1648f38e, 0x66d38203
    signatures = json.dumps([f"{name}(address)" for name in (lookup, create, setup)])
    source = f"import FormalEVM.EVM.Keccak\n#eval {signatures}.map FormalEVM.EVM.methodID\n"
    lake_build.build("FormalEVM.EVM.Keccak", stdout=subprocess.DEVNULL)
    result = lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                            input=source, text=True, stdout=subprocess.PIPE, check=True)
    return tuple(json.loads(result.stdout))


def build(child_init: bytes, *, lookup: str = "getExchange", create: str = "createExchange",
          setup: str = "setup", compact: bool = False) -> tuple[bytes, bytes]:
    """Return factory (creation, runtime). Only the ABI address comes from calldata."""
    if type(compact) is not bool:
        raise ValueError("expected a boolean compact flag")
    if type(child_init) is not bytes or not 0 < len(child_init) <= 24576:
        raise ValueError("expected nonempty child initcode fitting in the factory runtime")
    for name in (lookup, create, setup):
        if type(name) is not str or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]{0,254}", name):
            raise ValueError("expected a single method name")
    if lookup == create:
        raise ValueError("duplicate factory method name")
    get_id, create_id, setup_id = _selectors(lookup, create, setup)
    # Only the first two methods share an address and dispatch table.
    if get_id == create_id:
        raise ValueError(f"factory selector collision at {get_id:#010x}")

    code = Image()
    emit = code.emit
    # Both entry points take one canonical address. Ignore trailing calldata.
    emit("4 LOAD DUP1 160 SHR 36 SIZE LT OR VALUE OR @reject JUMPI")
    emit(f"0 LOAD 224 SHR DUP1 {get_id} EQ @lookup JUMPI")
    emit(f"{create_id} XOR DUP2 ISZERO OR @reject JUMPI")
    emit("DUP1 SLOAD @reject JUMPI")

    # Copy the whole template suffix. Keep token on stack.
    emit(f"{len(child_init)} DUP1 @template 0 CODECOPY 0 0")
    code.source.append(b"\xf0")  # CREATE
    emit("DUP1 ISZERO @reject JUMPI DUP1")
    code.source.append(b"\x3b")  # EXTCODESIZE
    emit("ISZERO @reject JUMPI")

    # CREATE reads its input without changing the parent's memory. Reuse an
    # existing selector when the whole ABI word also fits in the copied region.
    offset = child_init.find(setup_id.to_bytes(4, "big")) if compact else -1
    reused = 0 <= offset <= len(child_init) - 36
    if not reused:
        emit(f"{setup_id} 0 STORE")
        offset = 28
    emit(f"DUP2 {offset + 4} STORE")
    emit(f"0 0 36 {offset} 0 DUP6 GAS CALL ISZERO RETURNDATASIZE OR @reject JUMPI")
    emit("DUP1 SWAP2 SSTORE")
    if reused:
        # Lookup's first memory access is the return word. MSIZE is now 32.
        emit("0 STORE 32 0 RETURN")
        emit("lookup: DEST POP SLOAD 0 STORE MSIZE 0 RETURN")
    else:
        emit("reply: DEST 0 STORE 32 0 RETURN")
        emit("lookup: DEST POP SLOAD @reply JUMP")
    # Both the parent and its constructor can jump to an existing empty
    # revert in the template. Only use real instruction boundaries. Limit
    # the search so the <128-byte parent still uses PUSH1 for every jump.
    arm = bytes.fromhex("5b5f5ffd")
    starts = reversed(jumpdests(child_init[:128])) if compact else ()
    shared = next((pc for pc in starts if child_init.startswith(arm, pc)), None)
    if shared is None:
        emit("reject: DEST 0 0 REVERT template:")
        code.source.append(child_init)
    else:
        emit("template:")
        code.source.append(child_init[:shared])
        emit("reject:")
        code.source.append(child_init[shared:])
    runtime = code.link()
    reject = code.labels["reject"] if compact else None
    return creation({"slots": [], "initial": []}, {}, runtime, reject=reject), runtime
