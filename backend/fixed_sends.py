"""Untrusted lowering of strict ABI calls under the Fixed transient gate."""
from dataclasses import dataclass

from . import fixed_updates
from .fixed_remote import SOURCES


@dataclass(frozen=True)
class Send:
    name: str
    target: int
    tag: int
    args: tuple[str, ...]
    types: tuple[str, ...]
    writes: tuple[tuple[int, str], ...]
    caller: int | None

    @classmethod
    def parse(cls, row):
        def word(v):
            return type(v) is int and 0 <= v < 2**256

        if not isinstance(row, dict) or set(row) - {"caller"} != {
                "name", "target", "tag", "args", "types", "writes"}:
            raise ValueError("invalid external call plan")
        name, target, tag = row["name"], row["target"], row["tag"]
        args, types, writes = row["args"], row["types"], row["writes"]
        if (not isinstance(name, str) or not name or not word(target) or
                not word(tag) or tag >= 2**32 or "caller" in row and not word(row["caller"])):
            raise ValueError("invalid external call header or storage key")
        if not isinstance(types, list) or len(types) > 7 or any(t not in ("address", "uint256") for t in types):
            raise ValueError("expected address or uint256 inputs for external action")
        sources = {"sender", "self"} | {f"arg{i}" for i in range(len(types))}
        if not isinstance(args, list) or any(not isinstance(a, str) or a not in sources for a in args):
            raise ValueError("invalid external call arguments")
        if not isinstance(writes, list) or any(
                not isinstance(w, list) or len(w) != 2 or not word(w[0]) or
                not isinstance(w[1], str) or w[1] not in sources for w in writes):
            raise ValueError("invalid post-call write")
        return cls(name, target, tag, tuple(args), tuple(types), tuple(map(tuple, writes)), row.get("caller"))


def emit(calls, arm, emit, *, done):
    if not calls:
        return
    ack = ("GAS CALL ISZERO @reject JUMPI DEST RETURNDATASIZE 32 XOR @reject JUMPI "
           "0 MLOAD 1 XOR @reject JUMPI DEST JUMP")
    if len(calls) > 1:
        emit("acknowledge: DEST " + ack)
        ack = "@acknowledge JUMP"
    for i, call in enumerate(calls):
        arm(call.name)
        if "address" in call.types:
            emit(fixed_updates.address_checks(call.types, "@reject JUMPI"))
        if call.caller is not None:
            emit(f"{call.caller} SLOAD CALLER XOR @reject JUMPI")
        emit(f"{call.tag} 0 STORE")
        for k, src in enumerate(call.args, 1):
            emit(f"{SOURCES[src]} {32*k} STORE")
        emit(f"@accepted{i} 32 0 {4+32*len(call.args)} 28 0 {call.target} SLOAD {ack}")
        emit(f"accepted{i}: DEST")
        for slot, src in call.writes:
            emit(f"{SOURCES[src]} {slot} SSTORE")
        emit(done)
