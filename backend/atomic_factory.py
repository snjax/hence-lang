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
from scripts.gas_meter import intrinsic
from scripts.inventory_boot import creation
from scripts.segments import mem_cost
from .generate import Image, jumpdests, push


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

    ids = get_id, create_id, setup_id
    if not compact:
        runtime, _ = _link(child_init, ids, None, None)
        return creation({"slots": [], "initial": []}, {}, runtime), runtime

    # A PUSH2 reject in the runtime widens six jumps to save four bytes.
    # Include every possible PUSH1 site, even if boot itself needs PUSH2.
    arms = [None] + [pc for pc in reversed(jumpdests(child_init[:256]))
                     if child_init.startswith(b"\x5b\x5f\x5f\xfd", pc)]
    best = None
    for offset, fee in _payloads(child_init, setup_id):
        for shared in arms:
            runtime, reject = _link(child_init, ids, offset, shared)
            if len(runtime) > 24576:
                continue
            boot = creation({"slots": [], "initial": []}, {}, runtime, reject=reject)
            rank = _deploy_gas(boot, runtime), fee
            if best is None or rank < best[0]:
                best = rank, boot, runtime
    if best is None:
        raise ValueError("invalid Cancun runtime")
    return best[1], best[2]


def _deploy_gas(boot, runtime):
    # Nonpayable constructor, empty access list, Cancun. The standalone
    # header executes ISZERO and jumps to a JUMPDEST on the success path.
    head = 19 if boot[1] == 0x15 else 15
    words = (len(runtime) + 31) // 32
    return (intrinsic(boot) + 32000 + 2 * ((len(boot) + 31) // 32)
            + head + 16 + 3 * words + mem_cost(words) + 200 * len(runtime))


def _setup_fee(size, sig, offset):
    # SetupPayload.fee up to GAS. Only the final MSTORE can grow memory
    # past CODECOPY's rounded size for a four-byte match at the end.
    start = 28 if offset is None else offset
    extra = mem_cost((start + 36 + 31) // 32) - mem_cost((size + 31) // 32)
    literal = 8 - (sig == 0) if offset is None else 0
    return 24 - (start == 0) + literal + max(0, extra)


def _payloads(child, sig):
    tag = sig.to_bytes(4, "big")
    pos = child.find(tag)
    # The previous compact image reused the first match only when all
    # 36 bytes fit. Never spend more before GAS or switch a fast lookup
    # back to a shared return (extra JUMP and JUMPDEST).
    prior = pos if 0 <= pos <= len(child) - 36 else None
    limit = _setup_fee(len(child), sig, prior)
    if prior is None:
        yield None, limit
    seen = set()
    while pos >= 0:
        fee = _setup_fee(len(child), sig, pos)
        # Equivalent PUSH pairs leave all labels and both gas prices equal.
        operands = push(pos + 4) + push(pos)
        shape = len(operands), operands.count(0), fee
        if fee <= limit and shape not in seen:
            seen.add(shape)
            yield pos, fee
        pos = child.find(tag, pos + 1)


def _link(child_init, ids, offset, shared):
    get_id, create_id, setup_id = ids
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

    # CREATE reads its input without changing the parent's memory.
    reused = offset is not None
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
    if shared is None:
        emit("reject: DEST 0 0 REVERT template:")
        code.source.append(child_init)
    else:
        emit("template:")
        code.source.append(child_init[:shared])
        emit("reject:")
        code.source.append(child_init[shared:])
    runtime = code.link()
    return runtime, code.labels["reject"]
