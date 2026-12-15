"""Untrusted emitter for Fixed endpoints making one external word query.

The target is a storage key. The DSL and Remote.readOK must justify that the
value read there is an address and that the request matches the callee ABI.
"""
from dataclasses import dataclass

from . import fixed_updates


SOURCES = {"self": "ADDRESS", "sender": "CALLER",
           **{f"arg{i}": f"{4 + 32*i} LOAD" for i in range(7)}}


def argument_types(row):
    """Project the peer ABI in call order, including repeated inputs and context."""
    types = row.get("types", ["address"] * row.get("inputs", 0))
    return tuple(types[int(a[3:])] if a.startswith("arg") else "address" for a in row["args"])


def fields(types):
    atoms = {"uint256": ".scalar .uint", "address": ".scalar .address"}
    return ", ".join(atoms[t] for t in types)


@dataclass(frozen=True)
class Read:
    name: str
    target: int
    tag: int
    args: tuple[str, ...]
    output: int | None
    types: tuple[str, ...] = ()

    @property
    def inputs(self):
        return len(self.types)

    @classmethod
    def parse(cls, row):
        if not isinstance(row, dict) or set(row) - {"inputs", "types"} != {"name", "target", "tag", "args", "output"}:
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
        inputs = row.get("inputs", 0)
        if type(inputs) is not int or not 0 <= inputs <= 7:
            raise ValueError(f"invalid input width for {name}")
        if any(int(a[3:]) >= inputs for a in args if a.startswith("arg")):
            raise ValueError(f"invalid argument index for {name}")
        types = row.get("types", ["address"] * inputs)
        if (not isinstance(types, list) or len(types) != inputs or
                any(t not in ("address", "uint256") for t in types)):
            raise ValueError(f"invalid input types for {name}")
        return cls(name, target, tag, tuple(args), output, tuple(types))


STRICT_WORD = ("GAS STATICCALL ISZERO @reject JUMPI "
               "RETURNDATASIZE 32 XOR @reject JUMPI 0 MLOAD SWAP1 JUMP")


def direct_word(word="32"):
    return f"GAS STATICCALL RETURNDATASIZE {word} EQ AND ISZERO @reject JUMPI"


def emit(reads, arm, emit, *, done, inline=False, compact=True):
    """Inline individual strict reads or reuse the shared STATICCALL helper."""
    if not reads:
        return
    call = STRICT_WORD
    shared = len(reads) > 1 and not inline
    if shared:
        emit("read: DEST " + call)
        call = "@read JUMP"
    for i, r in enumerate(reads):
        arm(r.name)
        if "address" in r.types:
            # Locked actions acquire first. Any refusal rolls the lock back.
            emit(fixed_updates.address_checks(r.types, "@reject JUMPI"))
        # Right-align the selector at offset 28, immediately before the arguments.
        emit(f"{r.tag} 0 STORE")
        for k, src in enumerate(r.args, 1):
            offset = "MSIZE" if compact else 32*k
            emit(f"{SOURCES[src]} {offset} STORE")
        # No argument words means the selector is the only allocated word.
        # Replay must prove MSIZE both here and on return from the child.
        word = "MSIZE" if not shared and not r.args else "32"
        inputs = f"{word} 0 {4 + 32*len(r.args)} 28 {r.target} SLOAD"
        if not shared:
            # STATICCALL writes exactly the requested word on this success path.
            # A view can return it in place, and an action needs no return label.
            emit(f"{inputs} {direct_word(word)}")
            if r.output is None:
                emit(f"{word} 0 RETURN")
            else:
                emit(f"0 MLOAD {r.output} SSTORE {done}")
            continue
        ret = "reply" if r.output is None else f"save{i}"
        emit(f"@{ret} {inputs} {call}")
        if r.output is not None:
            emit(f"{ret}: DEST {r.output} SSTORE {done}")
