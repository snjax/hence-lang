"""Untrusted emitter for Fixed endpoints making one external word query.

The target is a storage key. The DSL and Remote.readOK must justify that the
value read there is an address and that the request matches the callee ABI.
"""
from dataclasses import dataclass


SOURCES = {"self": "ADDRESS", "sender": "CALLER"}


@dataclass(frozen=True)
class Read:
    name: str
    target: int
    tag: int
    args: tuple[str, ...]
    output: int | None

    @classmethod
    def parse(cls, row):
        if not isinstance(row, dict) or set(row) != {"name", "target", "tag", "args", "output"}:
            raise ValueError("invalid remote plan")
        name, target, tag, args, output = (row[k] for k in ("name", "target", "tag", "args", "output"))
        if not isinstance(name, str) or not name:
            raise ValueError("expected a remote endpoint name")
        if type(tag) is not int or not 0 <= tag < 2**32:
            raise ValueError(f"invalid external selector for {name}")
        if type(target) is not int or not 0 <= target < 2**256:
            raise ValueError(f"invalid target slot for {name}")
        if output is not None and (type(output) is not int or not 0 <= output < 2**256):
            raise ValueError(f"invalid output slot for {name}")
        if not isinstance(args, list) or any(not isinstance(a, str) or a not in SOURCES for a in args):
            raise ValueError(f"invalid argument sources for {name}")
        return cls(name, target, tag, tuple(args), output)


def emit(reads, arm, emit, *, done):
    """Use one strict STATICCALL helper for all views and locked actions."""
    if not reads:
        return
    call = ("GAS STATICCALL ISZERO @reject JUMPI "
            "RETURNDATASIZE 32 XOR @reject JUMPI 0 MLOAD SWAP1 JUMP")
    if len(reads) > 1:
        emit("read: DEST " + call)
        call = "@read JUMP"
    for i, r in enumerate(reads):
        arm(r.name)
        # Right-align the selector at offset 28, immediately before the arguments.
        emit(f"{r.tag} 0 STORE")
        for k, src in enumerate(r.args, 1):
            emit(f"{SOURCES[src]} {32*k} STORE")
        ret = "reply" if r.output is None else f"save{i}"
        emit(f"@{ret} 32 0 {4 + 32*len(r.args)} 28 {r.target} SLOAD {call}")
        if r.output is not None:
            emit(f"{ret}: DEST {r.output} SSTORE {done}")
