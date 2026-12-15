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
    before: tuple = ()

    @classmethod
    def parse(cls, row):
        def word(v):
            return type(v) is int and 0 <= v < 2**256

        if not isinstance(row, dict) or set(row) - {"caller", "following", "effect", "before"} != {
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
        before = row.get("before", [])
        if (not isinstance(before, list) or any(not isinstance(t, list) or len(t) != 3
                or t[0] not in (*fixed_updates.ARITHMETIC, "eq", "le", "lt") for t in before)):
            raise ValueError("invalid pre-call tests")
        sources.update(f"temp{i}" for i in range(fixed_updates.results(before)))
        if not isinstance(args, list) or any(not isinstance(a, str) or a not in sources for a in args):
            raise ValueError("invalid external call arguments")
        if not isinstance(writes, list) or any(
                not isinstance(w, list) or len(w) != 2 or not word(w[0]) or
                not isinstance(w[1], str) or w[1] not in sources for w in writes):
            raise ValueError("invalid post-call write")
        effect = row.get("effect")
        if effect is not None:
            if (writes or not isinstance(effect, dict) or set(effect) != {"tests", "writes", "logs"}
                    or not (effect["tests"] or before) or
                    any(not isinstance(t, list) or len(t) != 3 or t[0] not in fixed_updates.ARITHMETIC
                        for t in effect["tests"])):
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
                   tuple(following), effect, tuple(before))


# The lifter checks the conjunction at the GAS site, including the exact
# return length. A continuation (if any) stays below the six CALL operands.
DIRECT = "GAS CALL 0 MLOAD 1 EQ AND RETURNDATASIZE 32 EQ AND ISZERO @reject JUMPI"


def _windows(calls):
    """Factor the CALL window, passing only operands that differ between sites."""
    steps = [step for c in calls for step in (c, *c.following)]
    if len(steps) == 1:
        return False, False, False
    return True, len({s.target for s in steps}) > 1, len({len(s.args) for s in steps}) > 1


def _call(emit, step, i, j, shared, varying_slot, varying_size):
    size = 4 + 32 * len(step.args)
    if not shared:
        emit(f"32 0 {size} 28 0 {step.target} SLOAD {DIRECT}")
        return

    # Fall through once. Even with PUSH2 labels, for two calls the strict
    # check, entry, return JUMP and continuations cost 17 + 2 + 4 + 8 bytes
    # versus 2 * 17 inline. Sharing the window also saves at least seven
    # bytes per extra site at the cost of at most two SWAPs in the helper.
    ret = f"accepted{i}_{j}"
    emit(f"@{ret}")
    if varying_slot:
        emit(str(step.target))
    if varying_size:
        emit(str(size))
    if i == j == 0:
        emit("acknowledge: DEST")
        # Stack after setup (top first): slot, value=0, inOff=28, inSize,
        # outOff=0, outSize=32, return PC.
        if varying_slot:
            emit("0 SWAP1" if varying_size else f"0 {size}")
            emit("28 0 32 SWAP5")
        else:
            emit("0 32 SWAP2" if varying_size else f"32 0 {size}")
            emit(f"28 0 {step.target}")
        emit(f"SLOAD {DIRECT} JUMP")
    else:
        emit("@acknowledge JUMP")
    emit(f"{ret}: DEST")


def emit(calls, arm, emit, *, done):
    if not calls:
        return
    windows = _windows(calls)
    for i, call in enumerate(calls):
        arm(call.name)
        if "address" in call.types:
            emit(fixed_updates.address_checks(call.types, "@reject JUMPI"))
        if call.caller is not None:
            emit(f"{call.caller} SLOAD CALLER XOR @reject JUMPI")
        for part in fixed_updates.requirements(call.before, "@reject JUMPI"):
            emit(part)
        depth = fixed_updates.results(call.before)

        def source(src):
            if src.startswith("temp"):
                return fixed_updates.source_word(("temp", int(src[4:])), depth)
            return SOURCES[src]

        # Replies overwrite only word zero. The trace checker ensures that
        # retained words still encode exactly the next request's arguments.
        previous = ()
        for j, step in enumerate((call, *call.following)):
            emit(f"{step.tag} 0 STORE")
            for k, src in enumerate(step.args, 1):
                if k > len(previous) or src != previous[k - 1]:
                    emit(f"{source(src)} {32*k} STORE")
            previous = step.args
            _call(emit, step, i, j, *windows)
        for slot, src in call.writes:
            emit(f"{source(src)} {slot} SSTORE")
        if call.effect:
            for part in fixed_updates.effects(call.effect, "@reject JUMPI", depth):
                emit(part)
        emit(done)
