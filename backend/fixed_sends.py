"""Untrusted lowering of strict ABI calls under the Fixed transient gate."""
from collections import Counter
from dataclasses import dataclass
from functools import partial

from . import checked, fixed_updates
from .fixed_remote import SOURCES, STRICT_WORD, direct_word


@dataclass(frozen=True)
class Step:
    target: int
    tag: int
    args: tuple[str, ...]
    before: tuple = ()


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
    reads: tuple[int, ...] = ()
    # An optional final logical slot denotes the caller's cell in an
    # address-indexed field. The prefix [0, base) stays scalar.
    sender_base: int | None = None
    errors: dict | None = None

    @classmethod
    def parse(cls, row):
        def word(v):
            return type(v) is int and 0 <= v < 2**256

        optional = {"caller", "following", "effect", "before", "reads", "senderBase", "errors"}
        if not isinstance(row, dict) or set(row) - optional != {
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
        # A result exists only after its producing operation. Track the single
        # stack namespace shared by checked expressions and returned words.
        depth = 0

        def push():
            nonlocal depth
            sources.add(f"temp{depth}")
            depth += 1

        def tests(rows, what):
            if not isinstance(rows, list):
                raise ValueError(what)
            for t in rows:
                if (not isinstance(t, list) or len(t) != 3 or
                        t[0] not in (*fixed_updates.ARITHMETIC, "eq", "le", "lt")):
                    raise ValueError(what)
                for operand in t[1:]:
                    if (not isinstance(operand, list) or len(operand) != 2 or not word(operand[1])
                            or operand[0] not in ("temp", "arg", "lit", "slot", "caller", "time")
                            or operand[0] in ("arg", "temp") and f"{operand[0]}{operand[1]}" not in sources):
                        raise ValueError(what)
                if t[0] in fixed_updates.ARITHMETIC:
                    push()

        tests(before, "invalid pre-call tests")
        if "errors" in row:
            fixed_updates._validate_errors(dict(row, before=[], tests=before))
            for index, err in row["errors"].items():
                bound = fixed_updates.results(before[:int(index)])
                if any(k == "temp" and n >= bound for k, n in err["args"]):
                    raise ValueError("unavailable pre-call error temporary")
        if not isinstance(args, list) or any(not isinstance(a, str) or a not in sources for a in args):
            raise ValueError("invalid external call arguments")
        effect = row.get("effect")
        tail = row.get("following", [])
        if not isinstance(tail, list):
            raise ValueError("invalid call sequence")
        reads = row.get("reads", [])
        if (not isinstance(reads, list) or len(reads) > len(tail)
                or any(not word(i) or i > len(tail) for i in reads)
                or reads != sorted(set(reads))):
            raise ValueError("invalid read positions in external action")
        following = []
        # ABI replies exist only after their own STATICCALL has succeeded.
        for i in range(len(tail) + 1):
            if i in reads:
                push()
            if i == len(tail):
                break
            step = tail[i]
            if not isinstance(step, dict) or set(step) - {"before"} != {"target", "tag", "args"}:
                raise ValueError("invalid call step")
            local = step.get("before", [])
            tests(local, "invalid intermediate tests")
            if (not word(step["target"]) or not word(step["tag"]) or step["tag"] >= 2**32 or
                    not isinstance(step["args"], list) or
                    any(not isinstance(a, str) or a not in sources for a in step["args"])):
                raise ValueError("invalid nested external call")
            following.append(Step(step["target"], step["tag"], tuple(step["args"]), tuple(local)))
        if effect is not None:
            if (writes or not isinstance(effect, dict) or set(effect) != {"tests", "writes", "logs"}
                    or not (effect["tests"] or before)):
                raise ValueError("expected checked post-call arithmetic")
            tests(effect["tests"], "expected checked post-call arithmetic")
        if not isinstance(writes, list) or any(
                not isinstance(w, list) or len(w) != 2 or not word(w[0]) or
                not isinstance(w[1], str) or w[1] not in sources for w in writes):
            raise ValueError("invalid post-call write")
        base = row.get("senderBase")
        if "senderBase" in row:
            if not word(base) or not 0 < base <= 2**256 - 2**160 or writes or (effect and effect["logs"]):
                raise ValueError("expected a bounded caller column without direct writes or logs")
            if any(k >= base for k in [target, *(s.target for s in following), row.get("caller", 0)]):
                raise ValueError("contract addresses must be in the scalar prefix")
            if effect is None:
                if not any(v == ["slot", base] for step in following for _, a, b in step.before for v in (a, b)):
                    raise ValueError("caller column without a checked use")
                checked, updates = [], []
            else:
                checked, updates = effect["tests"], effect["writes"]
            keys = [k for k, _ in updates]
            if any(not word(k) or k > base for k in keys) or len(set(keys)) != len(keys):
                raise ValueError("invalid caller-column destinations")
            operands = [v for _, v in updates]
            for block in (before, *(s.before for s in following), checked):
                operands.extend(v for _, a, b in block for v in (a, b))
            if any(kind == "slot" and (not word(k) or k > base) for kind, k in operands):
                raise ValueError("read beyond caller column")
        return cls(name, target, tag, tuple(args), tuple(types), tuple(map(tuple, writes)), row.get("caller"),
                   tuple(following), effect, tuple(before), tuple(reads), base, row.get("errors"))


# The lifter checks the conjunction at the GAS site, including the exact
# return length. A continuation (if any) stays below the six CALL operands.
DIRECT = "GAS CALL 0 MLOAD 1 EQ AND RETURNDATASIZE 32 EQ AND ISZERO @reject JUMPI"


def _windows(calls):
    """Factor the CALL window, passing only operands that differ between sites."""
    if any(c.reads for c in calls):
        # Mixed helpers receive the actual address, including when it is
        # already cached after a read. They use a separate layout search.
        return False, False, False
    steps = [step for c in calls for step in (c, *c.following)]
    if len(steps) == 1:
        return False, False, False
    return True, len({s.target for s in steps}) > 1, len({len(s.args) for s in steps}) > 1


def release_options(calls, *, forecast):
    """Owners of the final shared unlock and savings per completed action."""
    terminal = [c.name for c in calls if not c.writes and not c.effect]
    if len(terminal) < 2 or not _windows(calls)[0]:
        return []
    # The earliest unchanged action already has a JUMPDEST. Reusing it
    # never lengthens a return address and costs no extra gas.
    choices = [(terminal[0], {})]
    if forecast and calls[0].writes:
        # In a low-volume profile, try attaching the release to the end
        # of a preceding commit. The extra JUMPDEST costs one gas only
        # upon success of the writer. The other calls skip its SSTOREs.
        choices.append((calls[0].name, {calls[0].name: -1}))
    return choices


def inline_savings(calls):
    """Dispatch-independent gas saved on a complete path of strict calls."""
    shared, slot, size = _windows(calls)
    if not shared:
        return {}
    # PUSH ret, DEST, JUMP ret, DEST = 13. Entering the helper by
    # jump adds 11. Each varying input adds one SWAP to the window.
    per_site = 24 + 3 * (slot + size)
    costs = {}
    for i, group in enumerate(_groups(calls)):
        for call, _ in group:
            costs[call.name] = per_site * (1 + len(call.following)) - (11 if i == 0 else 0)
    return costs


def inline_read_savings(calls):
    """Gas saved by inlining the strict STATICCALLs within each mixed method."""
    # Save 10 for fusing the guards, 16 for the return PC, both DESTs,
    # SWAP and JUMP, and 11 for jumping to the helper. The first read
    # falls through into the helper, including for aliases of that body.
    savings = {}
    for group in _groups(calls):
        n = len(group[0][0].reads)
        if n:
            saved = 37 * n - (0 if savings else 11)
            savings.update((call.name, saved) for call, _ in group)
    return savings


@dataclass(frozen=True)
class ReadWindow:
    label: str
    owner: tuple[int, int]
    forward: bool
    reuse_arg: bool
    borrowed: bool = False


def read_windows(calls, prefixes, queries, *, forward=False, borrowed=False):
    """Group repeated constant-context word requests by their actual ABI.

    Charge aliases, including views that jump into a mixed action, for the
    same path. Only physical sites count towards amortizing a shared body.
    """
    groups = _groups(calls)
    sites = {}
    for i, group in enumerate(groups):
        call = group[0][0]
        peak = 0
        previous = ()
        for j, step in enumerate((call, *call.following)):
            if j in call.reads and step.args in (("self",), ("sender",)):
                # A private site can use MSIZE on its first word or retain
                # the preceding argument across a one-word response.
                same = previous[:1] == step.args
                sites.setdefault((step.tag, step.args), []).append((i, j, not peak, same))
            previous = step.args
            peak = max(peak, len(previous))
    windows, costs = {}, Counter()
    pairs = {(p.sequence, j): p for p in prefixes for j in range(p.count)}

    displaced = {(p.sequence, 1) for p in prefixes if p.formula and p.formula.packed}
    final_copies = {(p.sequence, groups[p.sequence][0][0].reads[-1])
                    for p in prefixes if p.formula and p.formula.packed}

    def callers(use):
        i, j = use[:2]
        common = pairs.get((i, j))
        return len(groups[i]) + (len(queries[common.query][0]) if common else 0)

    for key, uses in sites.items():
        if len({u[0] for u in uses}) < 2 or len(uses) < 4:
            continue
        # The fallthrough site must enter before the argument store.
        owner = uses[0]
        if forward:
            owner = max((u for u in uses if not u[3]), key=callers, default=owner)
        reuse_arg = forward and not owner[3] and any(u[3] for u in uses)
        windows[key] = ReadWindow(f"readContext{len(windows)}", owner[:2], forward, reuse_arg, borrowed)
        for i, j, fresh, same in uses:
            # PUSH return, DEST, SWAP4, SWAP1, JUMP and return DEST = 19.
            # Only the owner site can fall through to the helper.
            penalty = (30 if (i, j) != owner[:2] else 19) + int(fresh)
            # A second entry adds DEST for writers and avoids an entire
            # ADDRESS/CALLER + PUSH1 + MSTORE for an unchanged argument.
            penalty += int(not same) if reuse_arg else 8 * int(same)
            common = pairs.get((i, j))
            # The last read already knows the continuation, eliminating a
            # whole return hop (DEST, DUP, JUMP) for both kinds of caller.
            if forward and common and j + 1 == common.count:
                penalty -= 12
            # Reuse the target below the return PC, except at the late
            # read. A displaced first reply also saves a restoring SWAP.
            if borrowed and (i, j) not in final_copies:
                penalty -= 3 + 3 * int((i, j) in displaced)
            for c, _ in groups[i]:
                costs[c.name] -= penalty
            if common:
                for view in queries[common.query][0]:
                    costs[view.name] -= penalty
    return windows, costs


@dataclass(frozen=True)
class CallWindow:
    tag: int | None
    owner: tuple[int, int]
    common: int | None = None


def share_payments(calls, windows, costs, weights=None):
    """Share the fixed CALL arguments and strict return check across widths.

    Each original helper retains its selector, return address and input size.
    Place the common tail at the busiest width, counting every occurrence
    including aliases. The linker compares gas with the original shape.
    """
    if len(windows) < 2:
        raise ValueError("sharing payments requires at least two widths")
    counts = {c.name: Counter(len(step.args) for j, step in enumerate((c, *c.following))
                             if j not in c.reads and len(step.args) in windows)
              for c in calls}

    def frequency(n):
        return sum(row[n] * (weights.get(name, 0) if weights is not None else 1)
                   for name, row in counts.items())

    entry = max(windows, key=frequency)
    result = {n: CallWindow(w.tag, w.owner, entry) for n, w in windows.items()}
    penalty = Counter(costs)
    for name, row in counts.items():
        # JUMPDEST for the fallthrough, PUSH/JUMP/JUMPDEST otherwise.
        penalty[name] -= sum(count * (1 if n == entry else 12) for n, count in row.items())
    return result, penalty


def call_windows(calls, *, relocate=False, share_first=True):
    """Factor repeated payment widths within mixed actions, then reuse across methods.

    Count physical sites, so aliases of the same body pay for the same
    fallthrough. Each selected width has one helper receiving a target
    address. The caller retains its own argument packing and return PC.
    """
    groups = _groups(calls)
    sites = {}
    for i, group in enumerate(groups):
        c = group[0][0]
        for j, step in enumerate((c, *c.following)):
            if j not in c.reads:
                sites.setdefault(len(step.args), []).append((i, j, step.tag))
    windows, costs = {}, Counter()
    for n, uses in sites.items():
        # Only build a batch helper for widths repeated within an action.
        if len({i for i, _, _ in uses}) == len(uses):
            continue
        # When the first request shares its selector, start its argument
        # buffer at offset 32 explicitly. Subsequent words can use MSIZE.
        tag = uses[0][2]
        if not all((j or share_first) and selector == tag for _, j, selector in uses):
            tag = None
        owner = max(uses, key=lambda u: len(groups[u[0]])) if relocate else uses[0]
        windows[n] = CallWindow(tag, owner[:2])
        for i, j, _ in uses:
            # Return PC, DEST, SWAP5, JUMP, DEST cost 16. Other sites
            # add PUSH + JUMP, so prefer the site reached by most aliases.
            for call, _ in groups[i]:
                costs[call.name] -= 16 if (i, j) == owner[:2] else 27
                # PUSH1 32 instead of MSIZE costs one extra gas.
                costs[call.name] -= int(j == 0 and n > 0 and tag is not None)
    return windows, costs


class InlineTooDeep(ValueError):
    """The shared path can address a deeper slot than the inline window."""


def repeated(calls):
    """One selector and target per batch, no intervening local state changes.

    Every shared helper entry must agree on the location of the target. Keep
    mixed reads, arithmetic bindings and post-call expressions on their own
    schedules. A method may still have a caller guard and publish results.
    """
    return bool(calls) and all(
        c.following and not c.reads and not c.effect
        and all(not s.before and (s.target, s.tag) == (c.target, c.tag)
                for s in (c, *c.following)) for c in calls)


def _batch_words(call):
    # Address checks already load their word. Count only request arguments
    # actually packed, since unchanged adjacent words remain in memory.
    uses, previous = Counter(), ()
    for step in (call, *call.following):
        uses.update(src for k, src in enumerate(step.args)
                    if k >= len(previous) or previous[k] != src)
        previous = step.args
    carried = bool(call.writes and call.writes[0][1].startswith("arg") and call.writes[0][1] in uses)
    uses.update(src for _, src in call.writes)
    return {i: uses[f"arg{i}"] for i, t in enumerate(call.types)
            if t == "address" and f"arg{i}" in uses}, carried


def batch_savings(calls, *, inline):
    """Successful-path gas saved relative to the same uncached layout."""
    swap = not inline and _windows(calls)[1]
    saved = {}
    for call in calls:
        n = 1 + len(call.following)
        # First SLOAD still cold. Later ones would already be warm. Each
        # cached target and selector uses a DUP, even at the first site.
        target = (n - 1) * (100 + (3 if call.target else 2)) - 3*n
        selector = (n - 1) * (3 if call.tag else 2) - 3*n
        words, carried = _batch_words(call)
        # Retain checked addresses via DUP1. A previously carried commit
        # argument instead needs reloading or duplicating from the cache.
        abi = sum(3*(count - 1) for count in words.values()) - 3*carried
        saved[call.name] = target + selector + abi + 3*n*swap
    return saved


def _call(emit, step, i, j, shared, varying_slot, varying_size, *, target, terminal=False,
          saved_target=False):
    size = 4 + 32 * len(step.args)
    if not shared:
        emit(f"32 0 {size} 28 0 {target} {DIRECT}")
        return

    # Fall through once. Even with PUSH2 labels, for two calls the strict
    # check, entry, return JUMP and continuations cost 17 + 2 + 4 + 8 bytes
    # versus 2 * 17 inline. Sharing the window also saves at least seven
    # bytes per extra site at the cost of at most two SWAPs in the helper.
    ret = "release" if terminal else f"accepted{i}_{j}"
    emit(f"@{ret}")
    if varying_slot:
        emit(target)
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
            emit("28 0")
        # Five CALL operands plus the return PC cover the saved target.
        # In a batch, Sequence.Trace.eval and Gate.Intact justify using the
        # same persistent slot after each acknowledged call under the lock.
        if saved_target:
            emit("DUP7")
        else:
            if not varying_slot:
                emit(str(step.target))
            emit("SLOAD")
        emit(f"{DIRECT} JUMP")
    else:
        emit("@acknowledge JUMP")
    if not terminal:
        emit(f"{ret}: DEST")


def _shape(call):
    """Number storage references in order of use, retaining all aliasing."""
    slots = {}

    def key(i):
        return slots.setdefault(i, len(slots))

    def value(src):
        return ("slot", key(src[1])) if src[0] == "slot" else tuple(src)

    def tests(rows):
        return tuple((op, value(a), value(b)) for op, a, b in rows)

    steps = tuple((tests(s.before), key(s.target), s.tag, s.args) for s in (call, *call.following))
    commit = None
    if call.effect:
        after = tests(call.effect["tests"])
        writes = tuple(sorted((key(k), value(v)) for k, v in call.effect["writes"]))
        commit = after, writes
    errors = tuple((index, err["selector"], tuple(map(value, err["args"])))
                   for index, err in sorted((call.errors or {}).items()))
    return (call.types, call.reads, steps, commit, errors), tuple(slots)


def _last_word(call, step, depth):
    # A fresh final result cannot already be in the request buffer. Its
    # last use is the MSTORE, before the five words of the call window.
    return bool(call.reads and step is call.following[-1] and not call.writes and not call.effect
                and step.args and step.args[-1] == f"temp{depth-1}" and fixed_updates.results(step.before))


def _headroom(call, keys, *, live=False):
    # Live keys sit below all returned words and arithmetic results. A
    # direct CALL and a STATICCALL both push five words before the target.
    depth = peak = 0
    for j, step in enumerate((call, *call.following)):
        depth += fixed_updates.results(step.before)
        if call.reads:
            if live and _last_word(call, step, depth):
                depth -= 1
            peak = max(peak, depth + 5)
        depth += int(j in call.reads)
    if call.effect:
        depth += fixed_updates.results(call.effect["tests"])
    width = len(call.effect["writes"]) if call.effect else 0
    return 16 - keys - max(peak, depth + max(2, width))


def _groups(calls, *, share_mixed=True):
    """Share checked paths up to a bijective renaming of storage keys."""
    groups = {}
    for i, call in enumerate(calls):
        # Direct writes, log payloads and caller gates have their own slot
        # operands. Only admit shapes accounting for every storage use.
        eligible = call.caller is None and not call.writes and not (call.effect and call.effect["logs"])
        if call.reads:
            eligible = eligible and share_mixed
        else:
            eligible = (eligible and call.effect and fixed_updates.results(call.before) >= 2
                        and not any(s.before for s in call.following))
        if eligible and call.sender_base is None:
            shape, keys = _shape(call)
            if _headroom(call, len(keys)) >= 0:
                groups.setdefault(shape, []).append((call, keys))
                continue
        groups[i] = [(call, ())]
    return list(groups.values())


def varying_keys(group):
    varying = [j for j, column in enumerate(zip(*(row[1] for row in group))) if len(set(column)) > 1]
    if group[0][0].reads:
        varying.reverse()  # First target on top for an in-place SLOAD.
    return varying


def _shared(group, i, arm, emit, *, retained=(), common=None):
    """Each gate leaves its own constants on the stack. Each trace is re-lifted."""
    varying = varying_keys(group)
    for n, (call, keys) in enumerate(group):
        arm(call.name)
        if "address" in call.types:
            emit(fixed_updates.address_checks(call.types, "@reject JUMPI", retained=retained))
        if common:
            emit(f"@{common.action}")
        for j in varying:
            emit(str(keys[j]))
        if n + 1 < len(group):
            emit(f"@sequence{i} JUMP")
    if len(group) > 1:
        emit(f"sequence{i}: DEST")
    return {group[0][1][j]: pos for pos, j in enumerate(varying)}


def _target_cache(call, keys, budget):
    """Replace a key only if all its uses are request destinations."""
    if not call.reads or not (keys or budget):
        return set()
    steps = (call, *call.following)
    counts = Counter(step.target for step in steps)
    keep = {slot for slot in counts if counts[slot] > 1}
    tests = [t for step in steps for t in step.before]
    if call.effect:
        tests.extend(call.effect["tests"])
        for k, (kind, i) in call.effect["writes"]:
            keep.discard(k)
            if kind == "slot":
                keep.discard(i)
    keep.difference_update(i for _, a, b in tests for kind, i in (a, b) if kind == "slot")
    if keys:
        return keep.intersection(keys)
    # Without incoming keys each retained address costs an extra stack
    # word. Spend those words where they eliminate the most warm loads.
    ranked = [k for k, _ in counts.most_common() if k in keep]
    return set(ranked[:budget])


def _fused(tests, i):
    # requirements() loads the bound once, before testing 0 < x ≤ bound.
    op, a, _ = tests[i]
    return i > 0 and op == "le" and tests[i - 1] == ["lt", ["lit", 0], a]


def _mixed_slots(call, budget):
    """Count actual SLOADs over guarded requests and the final effect."""
    reads = Counter()
    for tests in (call.before, *(s.before for s in call.following), call.effect["tests"]):
        for i, (_, a, b) in enumerate(tests):
            for v in ((b,) if _fused(tests, i) else (a, b)):
                if v[0] == "slot":
                    reads[tuple(v)] += 1
    reads.update(tuple(v) for _, v in call.effect["writes"] if tuple(v) in reads)
    return {key for key, n in reads.most_common(budget) if n > 1}


def guarded_arguments(call):
    """Positive input guards before the normal arithmetic cache starts."""
    for op, a, b in call.before:
        if op in fixed_updates.ARITHMETIC:
            break
        if op == "lt" and a == ["lit", 0] and b[0] == "arg":
            yield tuple(b)


def retained_arguments(call, budget, calls=(), *, from_checks=False):
    """Keep calldata at the first arithmetic use, optionally at an earlier positive guard."""
    # A stack-relative argument in place of CALLDATALOAD could otherwise
    # split a shared commit into separate post-CALL continuations.
    if any(c is not call and c.effect and c.effect["tests"] == call.effect["tests"] for c in calls):
        return set()
    counts = Counter()
    if from_checks:
        # One real load per entry guard, including fused 0 < n <= limit.
        # Retain at the original guard, never before a possible failure.
        counts.update(guarded_arguments(call))
    previous = ()
    for step in (call, *call.following):
        counts.update(tuple(v) for op, a, b in step.before if op in fixed_updates.ARITHMETIC
                      for v in (a, b) if v[0] == "arg")
        # A word reused unchanged in request memory has no load to save.
        for i, src in enumerate(step.args):
            if src.startswith("arg") and (i >= len(previous) or previous[i] != src):
                key = ("arg", int(src[3:]))
                if key in counts:
                    counts[key] += 1
        previous = step.args
    final = [tuple(v) for _, a, b in call.effect["tests"] for v in (a, b) if tuple(v) in counts]
    # Fused guards and paired effects can duplicate an operand. Count
    # only one final use on mixed paths. Preserve ordinary call layouts.
    if from_checks:
        final += [tuple(v) for _, v in call.effect["writes"] if tuple(v) in counts]
    counts.update(set(final) if call.reads else final)
    # One 6-gas load and N 3-gas DUPs beat N loads from the third use.
    return {k for k, count in counts.most_common(budget) if count >= 3}


def _cache(call, budget, reuse):
    """Prioritize repeated SLOADs. A calldata load costs 6, a DUP costs 3."""
    reads = Counter(tuple(v) for _, a, b in call.before for v in (a, b) if v[0] == "slot")
    reads.update(tuple(v) for _, a, b in call.effect["tests"] for v in (a, b) if tuple(v) in reads)
    keep = {k for k, count in reads.most_common(budget) if count > 1}
    if reuse and budget > len(keep):
        keep.update(retained_arguments(call, budget - len(keep)))
    return keep


def _paired_effect(effect, saved, resolve, depth, reject, *, compact_debits=False, funded=()):
    """Two checked changes by the same amount, stored in reverse order.

    Keep the saved second operand and one copy of the amount under the
    first calculation. SWAP2 puts the second operand on top of the amount
    and leaves the first result ready under the second. Nothing is written
    until both calculations succeed.
    """
    tests, writes = effect["tests"], effect["writes"]
    if len(tests) != 2 or len(writes) != 2:
        return
    (op, a, n), (other, b, m) = tests
    if (op not in ("add", "sub") or other not in ("add", "sub") or a[0] != "slot" or b[0] != "slot"
            or n != m or n[0] != "arg" or tuple(b) not in saved
            or writes != [[b[1], ["temp", depth + 1]], [a[1], ["temp", depth]]]):
        return
    top = resolve(b, depth)
    # A live slot on top can be consumed directly. The effect has no
    # remaining readers after the two results have reached the stack.
    extra = int(top != "DUP1")
    prefix = top if extra else ""

    def guard(kind, slot):
        if kind == "sub":
            return fixed_updates._debit(reject, compact_debits, proven=(tuple(slot), tuple(n)) in funded)
        return f"{checked.GUARDS['ADD!']} {reject}"

    amount, first = resolve(n, depth + extra), resolve(a, depth + extra + 2)
    return f"{prefix} {amount} DUP1 {first} {guard(op, a)} SWAP2 {guard(other, b)}"


def emit(calls, arm, emit, *, done, reuse=True, compact=True, inline=False, share_mixed=True,
         inline_mixed_reads=False, scale=True, simplify_div=True, live_targets=True, last_use=True,
         exit_owner=None, batch=False, prefixes=(), join_calls=None, mixed_slots=True, read_helpers=None,
         reuse_checks=True, cache_books=True, pair_effects=True, cache_args=True, compact_sequences=False, guard_costs=None):
    if not calls:
        return
    windows = (False, False, False) if inline else _windows(calls)
    batch = batch and repeated(calls)
    if batch and windows[0]:
        windows = (True, False, windows[2])
    if exit_owner is not None and not windows[0]:
        raise ValueError("a common release requires a shared CALL window")
    read_window = None
    reject = "@reject JUMPI"
    faults = []
    for i, group in enumerate(_groups(calls, share_mixed=share_mixed)):
        call = group[0][0]
        # The last strict CALL of an unchanged action can return straight
        # to any release. Intermediate CALLs and post-call effects retain
        # their own continuation. No jump is added on the shared path.
        terminal = exit_owner is not None and not call.writes and not call.effect
        finish = "release: DEST " + done if call.name == exit_owner else done
        retained = tuple(_batch_words(call)[0]) if batch else ()
        common = next((p for p in prefixes if p.sequence == i), None)
        keys = _shared(group, i, arm, emit, retained=retained, common=common)
        budget = 0
        # Keep the local snapshot emitter for logs and multiple writes.
        # Caller-indexed effects already stage every write in this emitter,
        # and _headroom accounts for all those simultaneous operands.
        snapshot = call.effect and (call.effect["logs"] or len(call.effect["writes"]) > 1)
        if live_targets and call.reads and (not snapshot or (cache_books and call.sender_base is not None)):
            budget = max(0, _headroom(call, len(keys), live=True))
        cached = _target_cache(call, keys, budget)
        pending_targets = cached.copy()
        packed = common and common.formula and common.formula.packed
        displaced = False
        if call.caller is not None:
            emit(f"{call.caller} SLOAD CALLER XOR {reject}")

        # A cached word lives across the external calls, with the same
        # storage obligation as a reload. Never hoist it over a failure edge.
        saved = {}
        pending = set()
        guarded_args = set()
        if (not call.reads and not any(s.before for s in call.following) and
                call.before and call.effect and not call.effect["logs"]):
            pending = _cache(call, max(0, _headroom(call, len(keys))), reuse)
        elif mixed_slots and call.reads and call.effect and budget > len(cached):
            # Reserve room for every retained destination.
            pending = _mixed_slots(call, budget - len(cached))
            if cache_args and budget > len(cached) + len(pending):
                room = budget - len(cached) - len(pending)
                ordinary = retained_arguments(call, room, calls)
                if guard_costs is not None and not call.errors:
                    extended = retained_arguments(call, room, calls, from_checks=True)
                    if ordinary <= extended:
                        guarded_args = extended.intersection(guarded_arguments(call))
                        # Forecast one load replaced by DUP per retained word
                        # on success. The actual bytes determine deploy cost.
                        for member, _ in group:
                            guard_costs[member.name] = 3 * len(guarded_args)
                pending.update(ordinary | guarded_args)
            budget -= len(pending)

        # A retired binding stays in DSL numbering (including nonzero
        # facts). Only physical offsets into the EVM stack change.
        retired = set()

        def key(k, depth):
            if k == call.sender_base:
                return f"CALLER {k} ADD"
            if k not in keys:
                return str(k)
            pos = keys[k]
            if displaced and pos == 0:
                pos = len(keys)
            return fixed_updates.source_word(("temp", pos), len(keys) + len(saved) + depth - len(retired))

        def resolve(v, depth):
            if tuple(v) in saved:
                return fixed_updates.source_word(("temp", saved[tuple(v)]), len(saved) + depth - len(retired))
            if v[0] == "slot":
                return key(v[1], depth) + " SLOAD"
            if v[0] == "temp":
                # Logical bind numbers exclude the words inserted by caching.
                if v[1] in retired:
                    raise ValueError("retired temporary is still live")
                pos = v[1] + sum(index <= v[1] for index in saved_at) - sum(t < v[1] for t in retired)
                if displaced and v[1] == 0:
                    pos = -len(keys)
                return fixed_updates.source_word(("temp", pos), len(saved) + depth - len(retired))
            return fixed_updates.source_word(v, depth)

        # Split only immediately before a new cache entry. Consecutive guards
        # in the same segment remain eligible for fusion.
        saved_at = []
        positive = set() if simplify_div else None
        funded = set()
        requirements = partial(fixed_updates.requirements, resolve=resolve, scale=scale, positive=positive,
                               zero_guard=compact_sequences, compact_debits=compact_sequences, funded=funded,
                               retained=saved if reuse_checks and call.reads and call.effect else None)

        def checks(tests, depth, consume=None):
            start = 0
            for index, (op, a, b) in enumerate(tests):
                if not pending:
                    break
                needed = pending.intersection(tuple(v) for v in (a, b)
                                              if v[0] == "slot" or op in fixed_updates.ARITHMETIC or
                                              (tests is call.before and op == "lt" and a == ["lit", 0]
                                               and tuple(v) in guarded_args))
                if needed:
                    if guarded_args and tests is call.before and index + 1 < len(tests) and _fused(tests, index + 1):
                        # Preserve the original bound-first order, including
                        # when a later shared checked suffix uses both words.
                        bound = tuple(tests[index+1][2])
                        if bound in pending and bound[0] == "slot":
                            needed.add(bound)
                    # Keep a fused guard intact and load its bound where the
                    # original emitter loads it, even after returned words.
                    split = index - int(bool(call.reads) and _fused(tests, index))
                    block = tests[start:split]
                    for part in requirements(block, reject, depth):
                        emit(part)
                    depth += fixed_updates.results(block)
                    for k in sorted(needed, key=lambda k: (k in guarded_args, k)):
                        emit(resolve(k, depth))
                        saved[k] = depth + len(saved)
                        saved_at.append(depth)
                    pending.difference_update(needed)
                    start = split
            for part in requirements(tests[start:], reject, depth, consume=consume):
                emit(part)
            return depth + fixed_updates.results(tests[start:])

        if call.errors:
            # Each typed check has its own failure edge. Never fuse it with
            # a neighbouring comparison or hoist a read across a failure.
            depth = 0
            for index, test in enumerate(call.before):
                target = reject
                if (err := call.errors.get(str(index))) is not None:
                    label = f"entryFault{i}_{index}"
                    faults.append(f"{label}: DEST {err['selector']} 0 STORE")
                    for offset, src in enumerate(err["args"], 1):
                        faults.append(f"{resolve(src, depth)} {32 * offset} STORE")
                    faults.append(f"{4 + 32 * len(err['args'])} 28 REVERT")
                    target = f"@{label} JUMPI"
                for part in requirements([test], target, depth):
                    emit(part)
                depth += fixed_updates.results([test])
        else:
            depth = checks(call.before, 0)
        if compact_sequences:
            # The entry tests dominate every continuation. ABI words
            # cannot change and only an already saved slot is the same
            # physical operand across a call. Never infer this for SLOAD.
            funded.update((tuple(slot), tuple(n)) for op, n, slot in call.before
                          if op == "le" and n[0] == "arg" and slot[0] == "slot" and tuple(slot) in saved)

        # A batch has no intermediate bindings. Between requests, the
        # selector and target cover at most seven checked address words.
        addresses = {f"arg{k}": f"DUP{2+len(retained)-j}" for j, k in enumerate(retained)}

        def source(src):
            if src in addresses:
                return addresses[src]
            if src.startswith("temp"):
                return resolve(("temp", int(src[4:])), depth)
            if src.startswith("arg"):
                return resolve(("arg", int(src[3:])), depth)
            return SOURCES[src]

        # Reuse a live argument at the boundary between the requests and
        # the commit. With no intermediate bindings all request sources are
        # absolute, so an extra word cannot change a later DUP's depth.
        tail = []
        if batch:
            # Only immutable ABI operands and the two stable request words
            # are live. Keep the address on top for both CALL layouts.
            emit(f"{call.tag} {call.target} SLOAD")
        if (compact and not batch and not call.reads and call.sender_base is None
                and not any(s.before for s in (call, *call.following))):
            tail = [f"{source(src)} {slot} SSTORE" for slot, src in call.writes]
            if call.effect:
                tail.extend(fixed_updates.effects(call.effect, reject, depth, reuse=reuse, scale=scale, positive=positive))
        carried = False
        # Replies overwrite only word zero. The trace checker ensures that
        # retained words still encode exactly the next request's arguments.
        # CALL and STATICCALL overwrite the first word but never shrink
        # memory. Only a new high-water mark may use MSIZE as its offset.
        peak = 0
        previous = ()
        for j, step in enumerate((call, *call.following)):
            if j and step.before:
                consume = None
                if (last_use and live_targets and call.reads and step is call.following[-1]
                        and not call.writes and not call.effect and step.target not in pending_targets):
                    # No continuation after this call. Keep every request
                    # argument, even if a previous MSTORE can be reused.
                    last = {v[1]: n for n, (_, a, b) in enumerate(step.before, 1)
                            for v in (a, b) if v[0] == "temp"}

                    def consume(index, at):
                        if last[index] != at or f"temp{index}" in step.args:
                            return False
                        retired.add(index)
                        return True

                if common and common.formula and step is call.following[-1]:
                    plan = common.formula
                    if packed:
                        # A late read copied its target. Consume the last
                        # reply rather than leaving two surplus words
                        # under the shared arithmetic.
                        rhs = resolve(step.before[0][2], depth)
                        emit(f"{rhs} SWAP1 {fixed_updates._debit(reject, compact_sequences)}")
                        retired.add(depth-1)
                        depth += 1
                    else:
                        depth = checks(step.before[:1], depth)
                    # The shared calculation leaves a return PC below its
                    # results. Track it as a stack word with no DSL binding.
                    assert len(saved) == len(retired) == int(plan.packed) and depth == plan.source
                    emit(plan.action())
                    saved[("return", j)] = depth
                    saved_at.append(depth)
                    retired.update(plan.retired)
                    depth = checks(step.before[1+plan.count:], depth+plan.count)
                else:
                    depth = checks(step.before, depth, consume)
            # Load only at the first actual request, never across its
            # guards. Preserve bind indices by recording the new word
            # like any other cached operand. If no space remains, replace
            # the shared key in place and restore the previous stack order.
            if step.target in pending_targets:
                n = len(keys) + len(saved) + depth - keys[step.target] - 1 if keys else None
                if not keys or (budget and n and not common):
                    emit(f"{key(step.target, depth)} SLOAD")
                    saved[("target", step.target)] = depth + len(saved)
                    saved_at.append(depth)
                    budget -= 1
                elif packed and j == 1:
                    assert n == 2
                    emit(f"SWAP{n} SLOAD")
                    displaced = True
                else:
                    emit(f"SWAP{n} SLOAD SWAP{n}" if n else "SLOAD")
                pending_targets.remove(step.target)
            width = len(step.args)
            joined = join_calls is not None and j not in call.reads and width in join_calls
            helper = (read_helpers.get((step.tag, step.args))
                      if read_helpers and j in call.reads else None)
            if not helper and (not joined or join_calls[width].tag is None):
                emit("DUP2 0 STORE" if batch else f"{step.tag} 0 STORE")
            for k, src in enumerate(() if helper else step.args, 1):
                if k > len(previous) or src != previous[k - 1]:
                    reserve_tag = j == 0 and k == 1 and joined and join_calls[width].tag is not None
                    offset = "MSIZE" if compact and k > peak and not reserve_tag else 32*k
                    operand = source(src)
                    if live_targets and k == len(step.args) and _last_word(call, step, depth):
                        assert operand == "DUP1"
                        operand = ""
                        depth -= 1
                    if tail and not carried and src.startswith("arg") and tail[0].startswith(operand + " "):
                        tail[0] = tail[0].removeprefix(operand + " ")
                        operand += " DUP1"
                        carried = True
                    emit(f"{operand} {offset} STORE")
            peak = max(peak, len(step.args))
            reused = step.args == previous[:1]
            previous = step.args
            # An inline read omits the shared helper's return PC. Unlike
            # CALL it also has no value operand before the address.
            direct_read = inline_mixed_reads and j in call.reads
            at = depth + (1 if windows[0] or joined or helper else 5 - int(direct_read))
            if step.target in keys and len(keys) + len(saved) + at - len(retired) - keys[step.target] > 16:
                raise InlineTooDeep("target outside inline CALL DUP window")
            address = ("target", step.target)
            target = resolve(address, at) if address in saved else key(step.target, at)
            if batch:
                target = "DUP6"
            elif not windows[0] and step.target not in cached:
                target += " SLOAD"
            end = common and j + 1 == common.count
            forward = end and helper and helper.forward
            if helper:
                ret = f"received{i}_{j}"
                # Keep the same stack under the reply. With a shared prefix
                # the continuation is already below the keys and replies.
                pc = f"DUP{len(keys) + depth + 1}" if forward else f"@{ret}"
                if helper.borrowed:
                    if packed and j == call.reads[-1]:
                        # The copied address doubles as a padding word
                        # once the measured reply is consumed.
                        emit(key(step.target, depth))
                        saved[("padding", j)] = len(saved) + depth
                        saved_at.append(depth)
                    elif target != "DUP2":
                        raise InlineTooDeep("no retained target below read continuation")
                    emit(pc)
                else:
                    emit(f"{pc} {target}")
                name = helper.label
                if (i, j) != helper.owner:
                    entry = name + "Same" if helper.reuse_arg and reused else name
                    emit(f"@{entry} JUMP")
                else:
                    # ABI payload and memory size are identical on both paths.
                    # Preserve the destination below the five call arguments.
                    selector = f"{step.tag} 0 STORE"
                    argument = f"{SOURCES[step.args[0]]} 32 STORE"
                    if helper.reuse_arg:
                        assert not reused
                        emit(f"{name}: DEST {argument} {name}Same: DEST {selector}")
                    else:
                        emit(f"{name}: DEST {selector} {argument}")
                    args = "32 0 36 28 DUP6" if helper.borrowed else "0 36 28 32 SWAP4"
                    emit(f"{args} {direct_word()} 0 MLOAD SWAP1 JUMP")
                if not forward:
                    emit(f"{ret}: DEST")
                depth += 1
            elif direct_read:
                # Earlier requests can leave memory larger than one word.
                emit(f"32 0 {4 + 32*len(step.args)} 28 {target} {direct_word()} 0 MLOAD")
                depth += 1
            elif j in call.reads:
                ret = f"received{i}_{j}"
                emit(f"@{ret} 32 0 {4 + 32*len(step.args)} 28 {target}")
                if read_window is None:
                    read_window = "capture"
                    emit(f"{read_window}: DEST {STRICT_WORD}")
                else:
                    emit(f"@{read_window} JUMP")
                # Each new symbolic reply remains on the EVM stack across
                # later requests, which overwrite the same memory window.
                emit(f"{ret}: DEST")
                depth += 1
            elif joined:
                ret = f"accepted{i}_{j}"
                emit(f"@{ret} {target}")
                if (i, j) != join_calls[width].owner:
                    emit(f"@payment{width} JUMP")
                else:
                    emit(f"payment{width}: DEST")
                    if join_calls[width].tag is not None:
                        emit(f"{join_calls[width].tag} 0 STORE")
                    # SWAP5 puts the address on top and the output size
                    # immediately above the return PC, below all operands.
                    emit(f"0 {4 + 32*width}")
                    common_width = join_calls[width].common
                    if common_width is not None and width != common_width:
                        emit(f"@paymentBody{common_width} JUMP")
                    else:
                        if common_width is not None:
                            emit(f"paymentBody{width}: DEST")
                        emit(f"28 0 32 SWAP5 {DIRECT} JUMP")
                emit(f"{ret}: DEST")
            else:
                _call(emit, step, i, j, *windows, target=target,
                      terminal=terminal and j == len(call.following), saved_target=batch)
            if end:
                if not forward:
                    emit(f"DUP{len(keys) + depth + 1} JUMP")
                emit(f"{common.action}: DEST")
        if terminal and call.name != exit_owner:
            continue
        if tail:
            for part in tail:
                emit(part)
            emit(finish)
            continue
        for slot, src in call.writes:
            emit(f"{source(src)} {slot} SSTORE")
        if pair_effects and call.sender_base is not None and call.effect and not pending and (
                pair := _paired_effect(call.effect, saved, resolve, depth, reject,
                                       compact_debits=compact_sequences, funded=funded)):
            emit(pair)
            for k, _ in call.effect["writes"]:
                emit(f"{key(k, depth)} SSTORE")
        elif call.effect and (keys or saved or pending or call.sender_base is not None):
            depth = checks(call.effect["tests"], depth)
            writes = call.effect["writes"]
            for pos, (_, v) in enumerate(reversed(writes)):
                operand = resolve(v, depth)
                # The top result can be consumed as the bottom word of
                # the snapshot. No further use after the last SSTORE.
                if reuse and pos == 0 and operand == "DUP1":
                    continue
                emit(operand)
                depth += 1
            for k, _ in writes:
                emit(f"{key(k, depth)} SSTORE")
                depth -= 1
        elif call.effect:
            for part in fixed_updates.effects(call.effect, reject, depth, reuse=reuse, scale=scale, positive=positive):
                emit(part)
        emit(finish)
    for part in faults:
        emit(part)
