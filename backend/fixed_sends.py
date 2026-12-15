"""Untrusted lowering of strict ABI calls under the Fixed transient gate."""
from dataclasses import dataclass

from . import fixed_updates
from .fixed_remote import SOURCES


@dataclass(frozen=True)
class Step:
    target: int
    tag: int
    args: tuple[str, ...]


@dataclass(frozen=True)
class Send:
    name: str
    target: int
    tag: int
    args: tuple[str, ...]
    types: tuple[str, ...]
    writes: tuple[tuple[int, str], ...]
    caller: int | None
    following: tuple[Step, ...] = ()
    effect: dict | None = None

    @classmethod
    def parse(cls, row):
        def word(v):
            return type(v) is int and 0 <= v < 2**256

        if not isinstance(row, dict) or set(row) - {"caller", "following", "effect"} != {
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
        effect = row.get("effect")
        if effect is not None:
            if (writes or not isinstance(effect, dict) or set(effect) != {"tests", "writes", "logs"}
                    or not effect["tests"] or any(test[0] not in ("add", "sub") for test in effect["tests"])):
                raise ValueError("expected checked post-call arithmetic")
        tail = row.get("following", [])
        if not isinstance(tail, list):
            raise ValueError("invalid call sequence")
        following = []
        for step in tail:
            if not isinstance(step, dict) or set(step) != {"target", "tag", "args"}:
                raise ValueError("invalid call step")
            if (not word(step["target"]) or not word(step["tag"]) or step["tag"] >= 2**32 or
                    not isinstance(step["args"], list) or
                    any(not isinstance(a, str) or a not in sources for a in step["args"])):
                raise ValueError("invalid nested external call")
            following.append(Step(step["target"], step["tag"], tuple(step["args"])))
        return cls(name, target, tag, tuple(args), tuple(types), tuple(map(tuple, writes)), row.get("caller"),
                   tuple(following), effect)


def emit(calls, arm, emit, *, done):
    if not calls:
        return
    shared = len(calls) > 1 or bool(calls[0].following)
    if shared:
        emit("acknowledge: DEST GAS CALL ISZERO @reject JUMPI DEST RETURNDATASIZE 32 XOR "
             "@reject JUMPI 0 MLOAD 1 XOR @reject JUMPI DEST JUMP")
    for i, call in enumerate(calls):
        arm(call.name)
        if "address" in call.types:
            emit(fixed_updates.address_checks(call.types, "@reject JUMPI"))
        if call.caller is not None:
            emit(f"{call.caller} SLOAD CALLER XOR @reject JUMPI")
        # Replies overwrite only word zero. The trace checker ensures that
        # retained words still encode exactly the next request's arguments.
        previous = ()
        for j, step in enumerate((call, *call.following)):
            emit(f"{step.tag} 0 STORE")
            for k, src in enumerate(step.args, 1):
                if k > len(previous) or src != previous[k - 1]:
                    emit(f"{SOURCES[src]} {32*k} STORE")
            previous = step.args
            window = f"32 0 {4+32*len(step.args)} 28 0 {step.target} SLOAD"
            if shared:
                emit(f"@accepted{i}_{j} {window} @acknowledge JUMP")
                emit(f"accepted{i}_{j}: DEST")
            else:
                # Status, ABI true and exact length must all hold.
                emit(f"{window} GAS CALL 0 MLOAD 1 EQ AND RETURNDATASIZE 32 EQ AND ISZERO @reject JUMPI")
        for slot, src in call.writes:
            emit(f"{SOURCES[src]} {slot} SSTORE")
        if call.effect:
            for part in fixed_updates.effects(call.effect, "@reject JUMPI"):
                emit(part)
        emit(done)
