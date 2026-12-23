"""Compile local Fixed transitions from their inferred symbolic storage deltas.

The plan is an untrusted hint. The bytecode lifter and FrameProof replay
consume the original endpoint and the linked image independently.
"""
from collections import Counter
from dataclasses import dataclass, replace
from enum import Enum
from fractions import Fraction

if __package__:
    from . import checked, fixed
else:
    import checked, fixed

DRIVER = fixed.ROOT / "scripts/FixedUpdates.lean"
EXPORT = "Hence.IR.Auto.Update.exportPlans"


def load(module, declaration):
    rows = fixed._evaluate(module, declaration, DRIVER, EXPORT,
                           "Hence.IR.Auto.InferUpdates", "Hence.EVM.Keccak")
    return Updates(rows)


def load_local(module, declaration):
    rows = fixed._evaluate(module, declaration, DRIVER, "Hence.IR.Auto.Update.exportLocalRows",
                           "Hence.IR.Auto.InferUpdates", "Hence.EVM.Keccak")
    if any(row["replay"] not in ("write", "event", "guarded") for row in rows):
        raise ValueError("unknown local replay mode")
    return Updates(rows)


@dataclass(frozen=True)
class BookSlot:
    base: int
    argument: int | None = None

    def __str__(self):
        owner = "CALLER" if self.argument is None else f"{4 + 32*self.argument} LOAD"
        return f"{owner} {self.base} ADD"


def book_row(row, width):
    """Resolve sender and ABI address columns of a local book before scheduling.

    Keep distinct inputs distinct for reuse. The snapshot scheduler handles
    possible aliases of input values at runtime.
    """
    if type(width) is not int or not 0 < width <= 2**256 - 2**160:
        raise ValueError("invalid local book column")
    columns = [BookSlot(width)] + [BookSlot(width, i) for i, kind in enumerate(row["types"]) if kind == "address"]

    def key(i):
        if type(i) is not int or not 0 <= i < width + len(columns):
            raise ValueError("slot outside the book columns")
        if i < width:
            return i
        return columns[i - width]

    return _map_slots(row, key)


def move_row(row, width):
    """A debit/credit prefix has two logical columns, independent of scalar storage."""
    if not row["tests"]:
        return dict(row, senderBase=width)
    if (row["types"] != ["address", "uint256"] or row["writes"]
            or type(width) is not int or not 0 < width <= 2**256 - 2**160):
        raise ValueError("invalid guarded move")

    def key(i):
        if type(i) is not int or i not in (0, 1):
            raise ValueError("unknown balance operand in a move")
        return BookSlot(width, None if i == 0 else 0)

    return dict(_map_slots(row, key), moveBase=width)


def _map_slots(row, key):
    def source(x):
        return ["slot", key(x[1])] if x[0] == "slot" else x

    writes = [[key(i), source(v)] for i, v in row["writes"]]
    # Multiple dynamic writes still require the alias-aware move scheduler.
    if sum(isinstance(k, BookSlot) for k, _ in writes) > 1:
        raise ValueError("multiple dynamic balance writes in a local update")
    if row.get("errors"):
        row = dict(row, errors={i: dict(err, args=[source(v) for v in err["args"]])
                                for i, err in row["errors"].items()})
    return dict(row,
                tests=[[op, source(a), source(b)] for op, a, b in row["tests"]],
                writes=writes,
                logs=[dict(log, args=[[idx, source(v)] for idx, v in log["args"]]) for log in row["logs"]])


def source_word(x, depth=0):
    kind, n = x
    if kind == "temp":
        if not 1 <= depth - n <= 16:
            raise ValueError("checked result outside EVM DUP window")
        return f"DUP{depth - n}"
    if kind == "arg":
        return f"{4 + 32*n} LOAD"
    if kind == "slot":
        return f"{n} SLOAD"
    if kind == "lit":
        return str(n)
    return {"caller": "CALLER", "time": "TIMESTAMP"}[kind]


address_checks = fixed.address_checks


ARITHMETIC = ("add", "sub", "mul", "div")


def results(tests):
    return sum(t[0] in ARITHMETIC or t[0] == "divUp" for t in tests)


def scale_word(x, k, depth, resolve=source_word):
    """For nonzero k, retain the low product p and test whether p/k differs from x."""
    src = resolve(x, depth)
    # Do not push a live DUP16 operand out of its window.
    args = (f"{src} {resolve(k, depth + 1)} SWAP1" if src.partition(" ")[0] == "DUP16"
            else f"{resolve(k, depth)} {resolve(x, depth + 1)}")
    return args + " DUP2 DUP2 MUL SWAP2 DUP3 DIV XOR"


def _scale(a, b, depth, resolve, positive=()):
    for k, x in ((a, b), (b, a)):
        if (k[0] == "lit" and 0 < k[1] < 2**256 or
                k[0] == "arg" and x[0] == "temp" and tuple(k) in positive):
            return scale_word(x, k, depth, resolve)


class Minimum(Enum):
    """Indexed payouts push the lower bound first and the final amount second."""

    INCLUSIVE = "le"
    STRICT = "lt"

    def jump(self, lower, paid, failure):
        # At JUMPI the stack contains the rejection bit. Test paid <= lower
        # directly for a strict bound, even when lower is the largest word.
        reject = "GT ISZERO" if self is Minimum.STRICT else "LT"
        return f"{lower} {paid} {reject} @{failure} JUMPI"


def requirements(tests, reject, depth=0, *, resolve=source_word, flip_mul=True, scale=True, positive=None,
                 consume=None, zero_guard=False, retained=None, compact_debits=False, funded=()):
    def known(x):
        return 0 < x[1] < 2**256 if x[0] == "lit" else tuple(x) in positive

    def operands(first, second, *, commute=False):
        # Reuse the top word on its last use. The consumer remaps subsequent
        # logical bindings to the shorter physical stack after both reads.
        if consume:
            for x, y in ((first, second), (second, first)) if commute else ((first, second),):
                if x[0] == "temp" and resolve(x, depth) == "DUP1":
                    rhs = resolve(y, depth)
                    if consume(x[1], i):
                        return rhs
                    break
        return f"{resolve(first, depth)} {resolve(second, depth+1)}"

    i = 0
    while i < len(tests):
        op, a, b = tests[i]
        i += 1
        proven = False
        if positive is not None:
            # A slot fact applies only to the same physical snapshot, never
            # a later SLOAD. Replies get a fresh index even for the same peer.
            snapshot = b[0] == "slot" and retained is not None and tuple(b) in retained
            if op == "lt" and a == ["lit", 0] and (snapshot or b[0] in ("arg", "temp")):
                positive.add(tuple(b))
            if ((op == "add" and (known(a) or known(b))) or
                    (op == "mul" and known(a) and known(b))):
                positive.add(("temp", depth))
            if op == "div" or (op == "divUp" and snapshot):
                # Only the successful edge of the first checked division
                # reaches later checks. Keep its guard unless already known.
                proven = known(b)
                if snapshot:
                    positive.add(tuple(b))
            if proven and op == "div":
                yield f"{operands(b, a)} DIV"
                depth += 1
                continue
        if op == "divUp":
            # Stack, top first: n d -> q n d -> d q n q -> (d*q < n) q.
            # Neither product nor sum can overflow. The ordinary DIV!
            # guard rejects zero even for a zero numerator.
            divide = "DIV" if proven else f"{checked.GUARDS['DIV!']} {reject}"
            yield f"{operands(b, a)} DUP2 DUP2 {divide} DUP1 SWAP3 MUL LT ADD"
            depth += 1
            continue
        if op in ARITHMETIC:
            # The EVM pops the left operand first. Keep one result per
            # source bind on the stack until the transition is committed.
            # The short block requires scale-aware replay.
            if op == "mul" and flip_mul and scale:
                facts = positive if retained is not None and positive is not None else ()
                if block := _scale(a, b, depth, resolve, facts):
                    yield f"{block} {reject}"
                    depth += 1
                    continue
            if compact_debits and op == "sub":
                guard = _debit(reject, True, proven=(tuple(a), tuple(b)) in funded)
                yield f"{operands(b, a)} {guard}"
                depth += 1
                continue
            guard = checked.GUARDS[op.upper() + "!"]
            # Sequence replay matches products in push order. Local replay
            # matches the same Checked.mul in EVM pop order.
            if op == "mul" and flip_mul:
                a, b = b, a
            args = operands(b, a, commute=op in ("add", "mul"))
            yield f"{args} {guard} {reject}"
            depth += 1
            continue
        # Fuse 0 < x && x <= limit. The source is read once and the two
        # failure edges are still independently checked by the lifter.
        if (op == "lt" and a == ["lit", 0] and i < len(tests)
                and tests[i][:2] == ["le", b]):
            yield f"{resolve(tests[i][2], depth)} {resolve(b, depth+1)} DUP1 ISZERO {reject} GT {reject}"
            i += 1
        elif zero_guard and op == "eq" and b == ["lit", 0]:
            yield f"{resolve(a, depth)} {reject}"
        elif op == "lt" and a == ["lit", 0]:
            yield f"{resolve(b, depth)} ISZERO {reject}"
        else:
            compare = {"eq": "XOR", "lt": "LT ISZERO", "le": "GT"}[op]
            yield f"{resolve(b, depth)} {resolve(a, depth+1)} {compare} {reject}"


def _payload_size(log):
    return 32 * sum(not indexed for indexed, _ in log["args"])


def _effects(writes, logs, depth, offset=0, *, reuse=False, stream_top=False, consume_field=None):
    """Preserve simultaneous assignment and log arguments in the pre-state."""
    # LOG copies its window immediately. Append each prefix to the memory
    # checked by EmitOp.logFrom, keeping every temporary live until the
    # final event. No SSTORE or external call intervenes between snapshots.
    for log in logs[:-1]:
        yield from _snapshot((), log, depth, offset)
        offset += _payload_size(log)
    yield from _snapshot(writes, logs[-1] if logs else None, depth, offset, reuse=reuse,
                         stream_top=stream_top, consume_field=consume_field)


def _reads_written(slots, reads):
    """Distinct ABI parameters and CALLER may select the same cell."""
    books = {k.base for k in slots if isinstance(k, BookSlot)}
    return any(kind == "slot" and (n in slots or isinstance(n, BookSlot) and n.base in books)
               for kind, n in reads)


def _snapshot(writes, log, depth, offset, *, reuse=False, stream_top=False, consume_field=None):
    args = log["args"] if log is not None else ()
    data = [v for indexed, v in args if not indexed]
    topics = [v for indexed, v in reversed(args) if indexed]
    slots = {k for k, _ in writes}
    if len(slots) != len(writes):
        raise ValueError("duplicate update target")
    reads = data + topics + [v for _, v in writes]
    # An existing return value can supply both the first event field
    # and every write of that word. No other temporary may be live.
    fields = data + topics
    top = (stream_top and depth == 1 and fields[:1] == [["temp", 0]]
           and all(v[0] != "temp" for v in fields[1:])
           and all(v[0] != "temp" or v == fields[0] for _, v in writes))
    if (depth and not top) or _reads_written(slots, reads):
        # Snapshots, including cycles like (a,b) := (b,a). No scratch slot.
        if depth + len(reads) > 1023:
            raise ValueError("update snapshot exceeds stack capacity")
        # Reuse repeated reads before any SSTORE. A staged copy can
        # bring a temporary back into reach even in a wide snapshot.
        seen = {}
        for x in topics + data[::-1] + [v for _, v in reversed(writes)]:
            key = tuple(x)
            if reuse and depth and not seen and key == ("temp", depth - 1):
                # Start the snapshot at the already computed top word.
                seen[key] = depth - 1
                continue
            if key in seen and depth - seen[key] <= 16:
                yield f"DUP{depth - seen[key]}"
            else:
                yield source_word(x, depth)
            seen[key] = depth
            depth += 1
        for k, _ in writes:
            yield f"{k} SSTORE"
        for i in range(len(data)):
            yield f"{offset+i*32} STORE"
    else:
        # No overwritten source. Delay writes that share a value with the
        # event and keep that value on the stack instead of loading twice.
        pending = []
        for k, v in writes:
            if v in data or v in topics:
                pending.append((k, v))
            else:
                yield f"{source_word(v)} {k} SSTORE"
        for i, v in enumerate(fields):
            # Once MSTORE has consumed the preceding field, a caller
            # can supply the next word directly under the stream head.
            supplied = top and (i == 0 or (i <= len(data) and consume_field and consume_field(v)))
            if not supplied:
                yield source_word(v)
            for k, x in pending:
                if x == v:
                    yield f"DUP1 {k} SSTORE"
            pending = [(k, x) for k, x in pending if x != v]
            if i < len(data):
                yield f"{offset+i*32} STORE"
    if log is not None:
        yield event_tail(log, offset)


def event_tail(log, offset=0):
    topics = sum(bool(indexed) for indexed, _ in log["args"])
    return f"{log['tag']} {_payload_size(log)} {offset} LOG{1 + topics}"


def final_event(row):
    """Only a terminal LOG with the same memory window can share an exit."""
    logs = row["logs"]
    if logs:
        offset = row.get("log_offset", 0) + sum(map(_payload_size, logs[:-1]))
        return event_tail(logs[-1], offset)


def effects(row, reject, depth=0, *, flip_mul=True, reuse=False, scale=True, positive=None):
    """Checked transition with any pre-call values still on the stack."""
    yield from requirements(row["tests"], reject, depth, flip_mul=flip_mul, scale=scale, positive=positive)
    depth += results(row["tests"])
    yield from _effects(row["writes"], row["logs"], depth, row.get("log_offset", 0), reuse=reuse)


def staged_event(row, reject, *, defer_inputs=False):
    """Reuse a checked value as the first topic while streaming event fields.

    Only for local transitions whose failing checks all revert to the same
    exit. No external edge can observe the tentative first write.
    """
    tests, writes, logs = row["tests"], row["writes"], row["logs"]
    if not (writes and len(logs) == 1 and results(tests) == 1
            and tests[-1][0] in ARITHMETIC):
        return None
    args = logs[0]["args"]
    if (len(args) != len(writes) or not args[0][0] or args[0][1] != ["temp", 0]
            or any(x != y for (_, x), (_, y) in zip(writes, args))
            or len({k for k, _ in writes}) != len(writes)
            or sum(indexed for indexed, _ in args) > 3):
        return None

    def immutable(x):
        return x[0] in ("arg", "caller", "lit", "time")

    # Pre-state snapshots and cycles use the normal simultaneous schedule.
    if any(not immutable(v) for _, v in writes[1:]):
        return None
    # A snapshot can share repeated calldata words across fields. Streaming
    # would load them again. Keep that cheaper schedule available.
    if len({tuple(v) for _, v in writes}) != len(writes):
        return None
    split = len(tests) - 1
    while defer_inputs and split and all(map(immutable, tests[split - 1][1:])):
        split -= 1
    parts = list(requirements(tests[:split], reject, zero_guard=True))
    parts.extend(requirements(tests[-1:], reject, flip_mul=False))
    parts.append(f"DUP1 {writes[0][0]} SSTORE")
    parts.extend(requirements(tests[split:-1], reject, 1))

    offset = row.get("log_offset", 0)
    cursor = offset
    topics = []
    for (slot, v), (indexed, _) in zip(writes[1:], args[1:]):
        store = f"{source_word(v)} DUP1 {slot} SSTORE"
        if indexed:
            topics.append(store)
        else:
            parts.append(f"{store} {cursor} STORE")
            cursor += 32
    # EVM supports at most three indexed fields. Push them in declaration
    # order then exchange the ends once: [a,b,c] -> [c,b,a] bottom first.
    if topics:
        parts.extend(topics)
        parts.append(f"SWAP{len(topics)}")
    parts.append(event_tail(logs[0], offset))
    return parts


def local_cost(code):
    """Relative success-path cost and bytes before resolving labels.

    Only compare plans with identical writes, memory expansion and logs.
    Their common costs and all cold slot surcharges cancel.
    """
    gas = size = 0
    for op in code.split():
        if op.isdecimal():
            n = int(op)
            gas += 3 if n else 2
            size += 1 + (n.bit_length() + 7) // 8
        else:
            gas += {"SLOAD": 100, "CALLER": 2, "TIMESTAMP": 2, "POP": 2,
                    "MUL": 5, "DIV": 5, "JUMPI": 10}.get(op, 3)
            size += 2 if op == "@reject" else 1
    return gas, size


def improves(old, new):
    """Compare straight-line successful paths, leaving cold surcharges out.

    Both paths touch the same set of slots. Label widths cannot increase
    if we only replace a path with fewer or equal bytes and guards.
    """
    if old == new:
        return False
    g, n = local_cost(new)
    h, m = local_cost(old)
    return g <= h and n <= m and (g < h or n < m)


def _retained(row, reject, keep):
    """Bind selected reads at their first test, before any write or event.

    Temps in the source count arithmetic results only. Renumber them as
    saved reads are pushed, including every use in the final snapshot.
    """
    saved, parts, block = {}, [], []
    base = depth = result = 0

    def resolve(word):
        return saved.get(tuple(word), word)

    for op, a, b in row["tests"]:
        pending = [w for w in dict.fromkeys((tuple(b), tuple(a))) if w in keep and w not in saved]
        if pending:
            parts.extend(requirements(block, reject, base, flip_mul=False))
            block.clear()
            for word in pending:
                parts.append(source_word(word))
                saved[word] = ["temp", depth]
                depth += 1
            base = depth
        block.append([op, resolve(a), resolve(b)])
        if op in ARITHMETIC:
            saved["temp", result] = ["temp", depth]
            depth += 1
            result += 1
    parts.extend(requirements(block, reject, base, flip_mul=False))
    writes = [(k, resolve(v)) for k, v in row["writes"]]
    logs = [dict(log, args=[(indexed, resolve(v)) for indexed, v in log["args"]]) for log in row["logs"]]
    parts.extend(_effects(writes, logs, depth, row.get("log_offset", 0), reuse=True))
    return parts


def retained_reads(row, reject, *, stage=False):
    """Compare bounded alternatives for a local method without external edges."""
    counts = Counter(tuple(w) for _, a, b in row["tests"] for w in (a, b) if w[0] in ("slot", "arg"))
    counts.update(tuple(w) for _, w in row["writes"] if tuple(w) in counts)
    counts.update(tuple(w) for log in row["logs"] for _, w in log["args"] if tuple(w) in counts)
    slots = {w for w, count in counts.items() if w[0] == "slot" and count > 1}
    if not slots:
        return None
    args = {w for w, count in counts.items() if w[0] == "arg" and count > 1}
    baseline = staged_event(row, reject) if stage else None
    baseline = baseline or list(effects(row, reject, flip_mul=False))
    best = None
    for keep in (slots, slots | args) if args else (slots,):
        if len(keep) + results(row["tests"]) > 16:
            continue
        try:
            parts = _retained(row, reject, keep)
        except ValueError:
            # A wide snapshot can push a live binding beyond DUP16.
            continue
        if improves(" ".join(best or baseline), " ".join(parts)):
            best = parts
    return best


def emit_effects(row, emit, reject, done, event, *, stage=False, defer_inputs=False, planned=None):
    """The linker may share a LOG and its exit with another action."""
    parts = planned
    if stage and parts is None:
        parts = staged_event(row, reject, defer_inputs=defer_inputs)
    parts = parts or effects(row, reject, flip_mul=False)
    if event is not None:
        # Identical indexed-only logs can have identical tails even within
        # one action. Place the jump by position, never by first match.
        *parts, last = parts
        if last != final_event(row):
            raise ValueError("inconsistent event exit")
    for part in parts:
        emit(part)
    if event is not None:
        label, first = event
        if not first:
            emit(f"@{label} JUMP")
            return
        emit(f"{label}: DEST")
        emit(last)
    emit(done)


def needs_sequence(row):
    """Pair writes replay typed failures directly in the local memory trace."""
    if "probe" in row:
        return False
    return ("pairBase" not in row and bool(row.get("errors"))) or "moveBase" in row


def pair_guard(row, denied):
    """Emit a Sequence.pairGuard prefix plus its out-of-line refusal.

    On success [allowance] remains on stack, with owner and caller in memory.
    This fragment does not schedule the remaining pair writes or their log.
    """
    error = row.get("errors", {}).get("0", {})
    tag = error.get("selector")
    if ("pairBase" not in row or row.get("types") != ["address", "address", "uint256"]
            or row.get("tests", [])[:1] != [["le", ["arg", 2], ["slot", 2]]]
            or error.get("args") != [["caller", 0], ["slot", 2], ["arg", 2]]
            or type(tag) is not int or not 0 < tag < 2**32):
        raise ValueError("unsupported typed allowance guard")
    key = fixed.pair_key("4 LOAD", "CALLER")
    return (f"{key} SLOAD DUP1 68 LOAD GT @{denied} JUMPI",
            f"{denied}: DEST {tag} 0 STORE CALLER 32 STORE 64 STORE 68 LOAD 96 STORE 100 28 REVERT")


def _validate_errors(row):
    errors = row["errors"]
    if not isinstance(errors, dict):
        raise ValueError("expected a guard error map")
    if not errors:
        return
    if type(row.get("ack", False)) is not bool or row.get("before") or "senderBase" in row:
        raise ValueError("typed guards require an ordinary void or bool update")
    guards = {str(i) for i, (op, _, _) in enumerate(row["tests"]) if op in ("eq", "lt", "le")}
    if not errors.keys() <= guards:
        raise ValueError("typed error must target a comparison")
    for err in errors.values():
        if (not isinstance(err, dict) or set(err) != {"selector", "args"}
                or type(err["selector"]) is not int or not 0 <= err["selector"] < 2**32
                or not isinstance(err["args"], list)):
            raise ValueError("invalid guard error payload")
        for kind, n in err["args"]:
            if kind == "slot" and isinstance(n, BookSlot):
                continue
            if (type(n) is not int or not 0 <= n < 2**256
                    or kind not in ("slot", "temp", "lit", "arg", "caller", "time")
                    or (kind == "arg" and n >= len(row["types"]))
                    or (kind in ("caller", "time") and n != 0)):
                raise ValueError("invalid guard error source")


def _typed_parts(row, reject, done, prefix, reuse_bounds, keep):
    """Bind repeated reads only on paths that already need the first read."""
    parts, faults, saved = [], [], {}
    emit = parts.append

    def resolve(src):
        return saved.get(tuple(src), src)
    # No SSTORE, external call or mutable temporary occurs in this prefix.
    # A comparison that fell through dominates all subsequent subtractions.
    funded = set()
    depth = result = 0
    for i, (op, a, b) in enumerate(row["tests"]):
        if row.get("probe") == i:
            emit("0 0 TSTORE")
        for word in (tuple(b), tuple(a)):
            if word in keep and word not in saved:
                emit(source_word(word))
                saved[word] = ["temp", depth]
                depth += 1
        target = reject
        if (err := row.get("errors", {}).get(str(i))) is not None:
            label = f"{prefix}_{i}"
            # A failure can only use bindings present at this branch.
            faults.append((label, err["selector"], list(map(resolve, err["args"])), depth))
            target = f"@{label} JUMPI"
        a, b = resolve(a), resolve(b)
        test = [op, a, b]
        covered = op == "sub" and (tuple(a), tuple(b)) in funded
        for part in requirements([test], target, depth, compact_debits=covered, funded=funded):
            emit(part)
        if reuse_bounds and op == "le":
            funded.add((tuple(b), tuple(a)))
        if results([test]):
            saved["temp", result] = ["temp", depth]
            depth += 1
            result += 1
    if row.get("probe") == len(row["tests"]):
        emit("0 0 TSTORE")
    if "moveBase" in row:
        base = row["moveBase"]
        src, dst = BookSlot(base), BookSlot(base, 0)
        amount = resolve(["arg", 1])
        available = resolve(["slot", src])
        debit = _debit(reject, True, proven=(tuple(available), tuple(amount)) in funded)
        emit(f"{source_word(amount, depth)} {source_word(available, depth+1)} {debit} {src} SSTORE")
        # Read the destination after the debit, even if the prefix saved a snapshot.
        emit(f"{source_word(amount, depth)} {dst} SLOAD {checked.GUARDS['ADD!']} {reject} {dst} SSTORE")
    writes = [(k, resolve(v)) for k, v in row["writes"]]
    logs = [dict(log, args=[(idx, resolve(v)) for idx, v in log["args"]]) for log in row["logs"]]
    parts.extend(_effects(writes, logs, depth, row.get("log_offset", 0), reuse=bool(keep)))
    emit(done)
    end = len(parts)
    for label, selector, args, depth in faults:
        # The last four bytes of the selector word precede the aligned arguments.
        emit(f"{label}: DEST {selector} 0 STORE")
        for i, src in enumerate(args, 1):
            emit(f"{source_word(src, depth)} {32*i} STORE")
        emit(f"{4 + 32*len(args)} 28 REVERT")
    return parts, end


def _typed_effects(row, emit, reject, done, prefix, *, reuse_bounds=True, cache=True):
    """Compare successful gas and complete size, including all failure blocks."""
    def variant(keep):
        parts, end = _typed_parts(row, reject, done, prefix, reuse_bounds, keep)
        return parts, local_cost(" ".join(parts[:end]))[0], local_cost(" ".join(parts))[1]

    best, gas, size = variant(set())
    if cache:
        counts = Counter(tuple(w) for _, a, b in row["tests"] for w in (a, b))
        if "moveBase" in row:
            counts.update([("arg", 1), ("arg", 1), ("slot", BookSlot(row["moveBase"]))])
        slots = {w for w, n in counts.items() if w[0] == "slot" and n > 1}
        args = {w for w, n in counts.items() if w[0] == "arg" and n > 1}
        for keep in (slots, slots | args) if args else (slots,):
            if not keep or len(keep) + results(row["tests"]) > 16:
                continue
            try:
                parts, g, n = variant(keep)
            except ValueError:
                continue  # snapshot would put a source out of reach
            if g <= gas and n <= size and (g < gas or n < size):
                best, gas, size = parts, g, n
    for part in best:
        emit(part)


def _indexed_row(row):
    """Translate only the recognised account plans, never literal pseudo-slot 2."""
    if "errors" in row:
        _validate_errors(row)
    if "pairBase" not in row and "senderBase" not in row:
        return row
    pair = "pairBase" in row
    base = row["pairBase" if pair else "senderBase"]
    # The last balance key must be below every bit-161-tagged pair.
    limit = 2**160 if pair else 2**256 - 2**160
    if type(base) is not int or not 0 < base <= limit:
        raise ValueError("invalid address range for local move")
    if (row.get("before") or type(row.get("ack", False)) is not bool
            or any(kind not in ("arg", "caller", "time", "lit")
                   or (kind == "arg" and (type(i) is not int or not 0 <= i < len(row["types"])))
                   for log in row["logs"] for _, (kind, i) in log["args"])):
        raise ValueError("unsupported local move plan")
    if not pair:
        if row["types"] != ["address", "uint256"] or row["tests"] or row["writes"]:
            raise ValueError("unsupported local move plan")
        return row
    grant = (row["types"] == ["address", "uint256"] and not row["tests"]
             and row["writes"] == [[2, ["arg", 1]]])
    tests = row["tests"]
    if errors := row.get("errors"):
        # Preserve the check order, including a single check on either
        # debit. Each failure edge exposes only the tested cell and actor.
        allowed = [(["le", ["arg", 2], ["slot", 2]], [["caller", 0], ["slot", 2], ["arg", 2]]),
                   (["le", ["arg", 2], ["slot", 0]], [["arg", 0], ["slot", 0], ["arg", 2]])]
        for i, test in enumerate(tests[:len(errors)]):
            check = (test, errors.get(str(i), {}).get("args"))
            if check not in allowed:
                raise ValueError("unsupported typed delegated guards")
            allowed.remove(check)
        tests = tests[len(errors):]
        grant = False
    delegated = (row["types"] == ["address", "address", "uint256"]
                 and row["writes"] == [[2, ["temp", 0]]]
                 and any(tests == [[op, ["slot", 2], ["arg", 2]]]
                         for op in ("sub", "subFinite")))
    if "senderBase" in row or "moveBase" in row or not (grant or delegated):
        raise ValueError("unsupported pair update plan")
    # The hash input remains in the first two words through the log.
    return dict(row, log_offset=64)


def _debit(reject, compact, *, proven=False):
    # Inputs are [available, amount, ...] (top first). Compare before
    # consuming them, so underflow never executes SUB. The lifted trace
    # contains the actual branch, revert and subtraction, not a SUB! hint.
    if proven:
        return "SUB"
    if compact:
        return f"DUP2 DUP2 LT {reject} SUB"
    return f"{checked.GUARDS['SUB!']} {reject}"


class Quotient(Enum):
    """Ordering of the unlimited allowance mask and unsigned debit check."""
    MASK_FIRST = 1
    CHECK_FIRST = 2


def _spend(row, emit, reject, owner, *, compact=False, framed=False, quotient=None, branch=None, invert_max=False):
    # Keep the original amount below the key and the checked operands.
    # The indexed LOG frame already has both constants at depth 3
    # when needed to store the spender and hash the two address words.
    emit(fixed.pair_key(owner, "CALLER", window_depth=3 if compact and framed else 0))
    _spend_at_key(row, emit, reject, compact=compact, quotient=quotient, branch=branch, invert_max=invert_max)


def _spend_at_key(row, emit, reject, *, compact=False, quotient=None, branch=None, invert_max=False):
    """Spend at the key on top of the amount. Preserve the amount for the balance move."""
    if row["tests"][0][0] == "subFinite":
        # Both guards are zero exactly at MAX. Only the zero test is shared.
        guard = "NOT" if invert_max else "1 ADD"
        if branch:
            # [allowance, key, amount, ...]. Drop both temporaries on the no-write edge.
            finite, move = branch
            emit(f"DUP1 SLOAD DUP1 {guard} @{finite} JUMPI POP POP @{move} JUMP")
            emit(f"{finite}: DEST DUP3 SWAP1")
        elif quotient is Quotient.CHECK_FIRST:
            # A word amount cannot exceed MAX. Test the original operands
            # first, then compute the effective debit only on success.
            # Same size and success cost, 22 less gas on a rejected debit.
            emit(f"DUP1 SLOAD DUP3 DUP2 LT {reject} DUP1 {guard} 0 LT DUP4 DIV SWAP1 SUB SWAP1 SSTORE")
            return
        elif quotient is Quotient.MASK_FIRST:
            # DIV by zero in the EVM returns zero. The divisor is one
            # for every finite allowance and zero just for unlimited.
            emit(f"DUP1 SLOAD DUP1 {guard} 0 LT DUP4 DIV SWAP1")
        else:
            emit("DUP1 SLOAD DUP3 DUP2 1 ADD ISZERO 8 SHL SHR SWAP1")
    else:
        emit("DUP2 DUP2 SLOAD")
    emit(f"{_debit(reject, compact)} SWAP1 SSTORE")


def _guarded_spend(row, emit, reject, prefix):
    """On success keep [available, key, amount] for the usual checked debit.

    On failure the selected balance is on top. Append the denial after the
    hash input, preserving the two memory words the lifted trace records.
    """
    emit(f"{fixed.pair_key('4 LOAD', 'CALLER')} DUP1 SLOAD")
    faults = []
    for i in range(len(row["errors"])):
        if row.get("probe") == i:
            emit("0 0 TSTORE")
        err = row["errors"][str(i)]
        label = f"{prefix}_{i}"
        balance = row["tests"][i][2] == ["slot", 0]
        if balance:
            emit(f"4 LOAD {row['pairBase']} ADD SLOAD")
        emit(f"DUP1 68 LOAD GT @{label} JUMPI")
        if balance:
            emit("POP")
        owner = source_word(err["args"][0])
        faults.append(f"{label}: DEST {err['selector']} 64 STORE {owner} 96 STORE "
                      "128 STORE 68 LOAD 160 STORE 100 92 REVERT")
    if row.get("probe") == len(row["errors"]):
        emit("0 0 TSTORE")
    mask = "DUP2 1 ADD ISZERO 8 SHL SHR " if row["tests"][-1][0] == "subFinite" else ""
    emit(f"DUP3 {mask}SWAP1 {_debit(reject, False)} SWAP1 SSTORE")
    return faults


def _pair_effects(row, emit, reject, prefix):
    if not row["tests"]:
        emit(f"36 LOAD {fixed.pair_key('CALLER', '4 LOAD')} SSTORE")
        return ()
    emit("68 LOAD")
    faults = ()
    if row.get("errors"):
        faults = _guarded_spend(row, emit, reject, prefix)
    else:
        _spend(row, emit, reject, "4 LOAD")
    _pair_move(row["pairBase"], emit, reject)
    return faults


def _pair_move(base, emit, reject):
    """Move the amount on top of the stack between the first two address arguments."""
    debit = f"{checked.GUARDS['SUB!']} {reject} SWAP1 SSTORE"
    emit(f"4 LOAD {base} ADD DUP2 DUP2 SLOAD {debit}")
    # Read after debit, including when owner == dst. All failed checks revert.
    emit(f"36 LOAD {base} ADD SWAP1 DUP2 SLOAD {checked.GUARDS['ADD!']} {reject} SWAP1 SSTORE")


def indexed_log(row):
    """Can the arguments used for the writes also feed the final LOG3?"""
    if row.get("errors") or len(row["logs"]) != 1 or ("senderBase" not in row and "pairBase" not in row):
        return False
    if row.get("log_offset", 0) != (64 if "pairBase" in row else 0):
        return False
    first, i = (["arg", 0], 1) if row["tests"] else (["caller", 0], 0)
    return row["logs"][0]["args"] == [[True, first], [True, ["arg", i]], [False, ["arg", i+1]]]


@dataclass(frozen=True)
class MoveLayout:
    joint: tuple[str, bool] | None = None
    zero: str | None = None
    reply: tuple[str, bool] | None = None
    empty_exit: str | None = None
    early_topic: bool = False
    late_window: bool = False
    sink_probe: bool = False
    reuse_amount: bool = False
    jump_nonzero: bool = False


@dataclass
class AllowanceMix:
    calls: int = 0
    unlimited: int = 0
    finite: int = 0
    unlimited_zero: int = 0
    finite_zero: int = 0

    def savings(self, move):
        """Branch versus compact quotient, averaged over all selector hits."""
        high, low = self.unlimited, self.finite
        if move.zero or move.empty_exit:
            high -= self.unlimited_zero
            low -= self.finite_zero
        # At MAX replace the quotient, checked debit and warm unchanged
        # SSTORE (144) with two jumps and two POPs (28). The shared tail
        # may save another PUSH/JUMP. Finite pays 20 instead of 16 and
        # needs a private JUMPDEST unless the joint move supplies one.
        bonus = 11 if move.joint and not move.joint[1] else 0
        dest = int(not move.joint)
        return Fraction((116 + bonus - dest) * high - (4 + dest) * low, self.calls)


def allowance_mix(rows, methods, history):
    """Estimate MAX usage from ordered requests, scoped to each deployment.

    This is a build hint only. Assume well-formed grants succeed and unknown
    keys are finite. Do not use claimed receipts or infer any proof facts.
    """
    pairs = {methods[name][0]: (name, row) for name, row in rows.items() if "pairBase" in row}
    stats, high = {}, set()
    for target, sender, value, data in history:
        pair = pairs.get(int.from_bytes(data[:4].ljust(4, b"\0"), "big"))
        if pair is None:
            continue
        name, row = pair
        op = row["tests"][0][0] if row["tests"] else None
        candidate = op == "subFinite" and indexed_log(row)
        if candidate:
            mix = stats.setdefault(name, AllowanceMix())
            mix.calls += 1
        width = 4 + 32 * len(row["types"])
        if value or len(data) < width or any(data[4:16]) or (op and any(data[36:48])):
            continue
        first = int.from_bytes(data[16:36], "big")
        n = int.from_bytes(data[width - 32:width], "big")
        if not op:
            key = target, sender, first
            (high.add if n == 2**256 - 1 else high.discard)(key)
            continue
        key = target, first, sender
        if op == "sub" and n:
            high.discard(key)
        if candidate:
            if key in high:
                mix.unlimited += 1
                mix.unlimited_zero += n == 0
            else:
                mix.finite += 1
                mix.finite_zero += n == 0
    return stats if any(m.unlimited for m in stats.values()) else {}


def joint_moves(rows, *, size_keys=False, delegated_first=False, skip_unlimited=False):
    """Merge the two checked balance writes and LOG across different memory frames."""
    uses = {}
    for name, row in rows.items():
        if row["logs"]:
            key = event_tail(row["logs"][-1]), row.get("ack", False)
            uses.setdefault(key, []).append(name)
    joins, costs = {}, {}
    for i, names in enumerate(uses.values()):
        # Do not split a shared LOG exit already used by other methods.
        if len(names) != 2 or not all(indexed_log(rows[n]) for n in names):
            continue
        direct, delegated = sorted(names, key=lambda n: bool(rows[n]["tests"]))
        a, b = rows[direct], rows[delegated]
        if "senderBase" not in a or not b["tests"] or a["senderBase"] != b["pairBase"]:
            continue
        label = f"move{i}"
        joins[direct] = MoveLayout((label, not delegated_first))
        joins[delegated] = MoveLayout((label, delegated_first))
        # DUP3 instead of PUSH0/1, SWAP2, DEST and one PUSH + JUMP.
        # MSIZE costs the same as PUSH0 on the direct path.
        extra = 11 if delegated_first else 0
        # A private skip branch already pays for the DEST after SSTORE.
        # Share that destination with the move. Price the more expensive
        # completed path: a finite allowance jumps to the tail, whereas
        # MAX can jump there directly without this extra PUSH + JUMP.
        reused = skip_unlimited and b["tests"][0][0] == "subFinite"
        costs[direct], costs[delegated] = -5 + int(size_keys) - extra, -15 + extra + int(reused)
    return joins, costs


def move_amount_offset(row):
    """Locate the indexed debit amount from the checked shape, independent of its ABI name."""
    if indexed_log(row) and (row["tests"] or "senderBase" in row):
        return 68 if row["tests"] else 36
    return None


def zero_move_percent(rows, methods, requests):
    offsets = {methods[name][0]: pos for name, row in rows.items()
               if (pos := move_amount_offset(row)) is not None}
    moves = zeros = 0
    for _, value, data in requests:
        pos = offsets.get(int.from_bytes(data[:4], "big"))
        if (pos is None or value or len(data) < pos + 32 or
                any(data[4:16]) or (pos == 68 and any(data[36:48]))):
            continue
        moves += 1
        zeros += not any(data[pos:pos+32])
    return (100 * zeros + moves // 2) // moves if moves else 0


def zero_moves(rows, joins, percent, *, skip_unlimited=False):
    """Price a zero path for each indexed debit, never for a grant.

    Estimate one cold balance and, for delegated moves, one cold allowance
    even for self-transfers. SLOAD + no-op SSTORE costs 2200 per key.
    With skip_unlimited count only SLOAD for the allowance: the MAX
    path has no SSTORE and its frequency is unknown.
    The branch costs 19 gas and the join 1. A delegated nonzero transfer
    also replaces the empty log window with the post-hash window.
    """
    moves, savings = {}, {}
    for i, (name, row) in enumerate(rows.items()):
        if move_amount_offset(row) is None:
            continue
        joint = joins[name].joint if name in joins else None
        label = joint[0] if joint else f"solo{i}"
        moves[name] = MoveLayout(joint, f"{label}_zero")
        if row["tests"]:
            skips_store = skip_unlimited and row["tests"][0][0] == "subFinite"
            savings[name] = (43 if skips_store else 44) * percent - (30 if joint else 35)
        else:
            savings[name] = 22 * percent - 20
    return moves, savings


def late_windows(rows, moves, percent):
    """Derive both LOG arguments at the joint exit from the live memory size."""
    result, adjustment = dict(moves), {}
    for name, move in moves.items():
        if not move.joint or not move.zero:
            continue
        result[name] = replace(move, late_window=True)
        # Replace PUSH0 and PUSH1 with SWAP1, DUP2 and PUSH1. A delegated
        # nonzero debit also drops SWAP2, POP, PUSH1 and SWAP2.
        saved = Fraction(11 * (100 - percent), 100) if rows[name]["tests"] else 0
        adjustment[name] = saved - 4
    return result, adjustment


def credit_savings(skipped_percent):
    """One fewer DUP or SWAP per executed credit. A zero shortcut skips it."""
    return Fraction(3 * (100 - skipped_percent), 100)


def can_jump_nonzero(row, move):
    """Two adjacent jumps, never the delegated test preceding an allowance debit."""
    return bool(move.joint and not move.joint[1] and move.zero and move.late_window
                and not row["tests"] and "senderBase" in row)


def jump_savings(percent):
    """Drop ISZERO (3) and swap which path pays PUSH + JUMP (11)."""
    return 3 + Fraction(11 * (100 - 2 * percent), 100)


def cold_moves(rows, joins, *, reuse_amount=False):
    """Offer a zero bypass on top of a compact joint debit schedule.

    Compare deployment alone, shared grant replies, ordinary debits,
    rejected debits and zero self-transfers. Reuse the same per-path
    pricing as a weighted forecast. No estimated event frequencies.
    """
    pair = {n: move for n, move in joins.items() if move.joint}
    if not pair or any(m.zero for m in pair.values()):
        return None
    moves = {n: rows[n] for n in pair}
    grants = [m for m in joins.values() if not m.joint and m.reply]
    if not grants or not all(m.early_topic for m in grants):
        return None

    # A cold access with one balance slot even when src == dst.
    # Include the allowance slot only for delegated debits.
    savings = [0, -12]  # no call, or PUSH + JUMP + DEST for a grant
    for percent in (0, 100):
        direct, gas = zero_moves(moves, pair, percent)
        late, extra = late_windows(moves, direct, percent)
        if late.keys() != pair.keys():
            return None
        for name in pair:
            delta = gas[name] + extra[name]
            if can_jump_nonzero(rows[name], late[name]):
                delta += jump_savings(percent)
            if reuse_amount:
                # Both schedules shorten a nonzero credit. The bypass
                # gains less when the baseline already shortened it.
                delta += credit_savings(percent) - credit_savings(0)
            # On success replace the entry probe (104) by the first
            # effect. Shared LOG adds a destination. On a rejection the
            # probe still runs and the zero bypass still has to be paid.
            if delta + 103 <= 0:
                return None
            savings.append(delta + 103)
            if percent == 0:
                savings.append(delta)
    return joins | {n: replace(m, zero=late[n].zero, late_window=True)
                    for n, m in pair.items()}, savings


def shared_zero(moves, joins, percent):
    """Use a compatible direct move's empty-memory exit before hashing.

    Private checked debits then need no LOG frame. On a zero transfer
    this saves 4 gas; on nonzero transfers it saves 14 (including the
    old join's JUMPDEST). joint_moves has checked the event and reply.
    """
    exits = {plan.joint[0]: moves[name].zero for name, plan in joins.items() if plan.joint[1]}
    changed = {name: MoveLayout(empty_exit=exits[plan.joint[0]])
               for name, plan in joins.items() if not plan.joint[1]}
    return moves | changed, dict.fromkeys(changed, 14 - percent // 10)


def joint_replies(rows, joins, *, early_topic=False):
    """A grant and a joint move can use one LOG3 and boolean return.

    Each path still prepares its own topics, data offset and length.
    Never break an existing shared event exit with other callers.
    """
    owner = next((name for name, plan in joins.items()
                  if plan.joint and plan.joint[1] and rows[name].get("ack")), None)
    if owner is None:
        return None
    counts = Counter((final_event(row), row.get("ack", False)) for row in rows.values())
    grants = [name for name, row in rows.items()
              if "pairBase" in row and not row["tests"] and row.get("ack")
              and indexed_log(row) and counts[event_tail(row["logs"][0], 64), True] == 1]
    if not grants:
        return None
    label = "logReply"
    shared = dict(joins)
    shared[owner] = replace(joins[owner], reply=(label, True), early_topic=early_topic)
    shared.update({name: MoveLayout(reply=(label, False), early_topic=early_topic) for name in grants})
    # One JUMPDEST for each caller of the shared move, and an extra
    # PUSH + JUMP + JUMPDEST and an optional SWAP2 on the grant path.
    gains = {name: -1 for name, plan in joins.items()
             if plan.joint and plan.joint[0] == joins[owner].joint[0]}
    return shared, gains | dict.fromkeys(grants, -12 if early_topic else -15)


def _indexed_log(row, emit, reject, done, event, layout, compact, quotient, size_keys, skip_label, invert_max):
    # Keep [dst, src, (offset, size), amount] bottom first. A zero
    # delegated move did not populate the hash scratch space, so its
    # event starts at 0. Each branch reaches the LOG with its own offset.
    offset = row.get("log_offset", 0)
    join = layout.joint if layout else None
    zero = layout.zero if layout else None
    reply = layout.reply if layout else None
    framed = join or reply or (zero and row["tests"])
    window = f"{0 if zero else offset} 32" if framed else ""
    log = row["logs"][0]
    early_grant = reply and layout.early_topic and not reply[1]
    if early_grant:
        # The grant has its own topic. Put [tag, size, offset] on the
        # stack in LOG order, then jump past the joint move's SWAP2.
        window = f"{log['tag']} 32 {offset}"
    # A balance or allowance debit can reject before the first store.
    # The credit check always follows a store and uses the ordinary exit.
    debit_reject = "@debitFailure JUMPI" if layout and layout.sink_probe else reject
    late = layout and layout.late_window
    if late:
        if not (size_keys and zero and join):
            raise ValueError("a late LOG window requires MSIZE and joint debit exits")
        window = ""
    src = 4 if framed and not late else 2
    if row["tests"]:
        emit(f"36 LOAD 4 LOAD {window} 68 LOAD")
        if layout and layout.empty_exit:
            emit(f"DUP1 ISZERO @{layout.empty_exit} JUMPI")
        elif zero:
            emit(f"DUP1 ISZERO @{zero} JUMPI" + ("" if late else f" SWAP2 POP {offset} SWAP2"))
        branch = None
        if skip_label and row["tests"][0][0] == "subFinite":
            branch = (skip_label + ".finite", join[0] if join else skip_label + ".move")
        _spend(row, emit, debit_reject, f"DUP{src}", compact=compact, framed=framed and not late, quotient=quotient,
               branch=branch, invert_max=invert_max)
        if branch and not join:
            emit(f"{branch[1]}: DEST")
    else:
        emit(f"4 LOAD CALLER {window} 36 LOAD")
        if layout and layout.jump_nonzero:
            # Both destinations consume the same stack, including the
            # amount for LOG3. JUMPI itself tests whether it is nonzero.
            if not can_jump_nonzero(row, layout):
                raise ValueError("nonzero jump requires two direct debit exits")
            emit(f"DUP1 @{join[0]} JUMPI @{zero} JUMP")
            return
        if zero:
            emit(f"DUP1 ISZERO @{zero} JUMPI")
    if "pairBase" in row and not row["tests"]:
        if early_grant:
            key = fixed.pair_key("CALLER", "DUP7", window_depth=(5, 3))
        else:
            key = fixed.pair_key("CALLER", "DUP6" if framed else "DUP4", window_depth=4 if framed else 0)
        emit(f"DUP1 {key} SSTORE")
    else:
        if join:
            label, first = join
            if not first:
                emit(f"@{label} JUMP")
                return
            emit(f"{label}: DEST")
        base = row["pairBase"] if row["tests"] else row["senderBase"]
        # Only reuse the key, never the balance. A self-transfer must
        # check the debit and then credit the updated slot.
        emit(f"DUP{src} {base} ADD DUP2 DUP2 SLOAD {_debit(debit_reject, compact)} SWAP1 SSTORE")
        if layout and layout.reuse_amount:
            # [key, amount, ...] -> [sum, key, amount, ...]. The carry
            # predicate sum < amount uses the preserved event argument.
            credit = "DUP1 SLOAD DUP3 ADD DUP3 DUP2 LT"
        else:
            credit = f"DUP2 DUP2 SLOAD {checked.GUARDS['ADD!']}"
        emit(f"DUP{src+1} {base} ADD {credit} {reject} SWAP1 SSTORE")
    # A LOG word is appended at the end of the hash scratch area. Even a
    # shared tail sees the right offset (zero on the path skipping KECCAK).
    if early_grant:
        emit(f"{'MSIZE' if size_keys else 'DUP2'} STORE @{reply[0]} JUMP")
        return
    if zero:
        emit(f"{zero}: DEST")
    if framed:
        if late:
            # [dst, src, amount] -> [dst, src, offset, 32, tag]. Read
            # MSIZE before storing. It is 64 after the hash and 0 otherwise.
            emit(f"MSIZE SWAP1 DUP2 STORE 32 {log['tag']}")
        else:
            emit(f"{'MSIZE' if size_keys else 'DUP3'} STORE {log['tag']}")
        if reply:
            label, first = reply
            if not first:
                emit(f"@{label} JUMP")
                return
            if layout.early_topic:
                emit("SWAP2")
            emit(f"{label}: DEST")
        if not reply or not layout.early_topic:
            emit("SWAP2")
        emit(f"LOG3 {done}")
    else:
        start = "MSIZE" if size_keys and offset else offset
        emit_effects(row, emit, reject, done, event, planned=[f"{start} STORE", event_tail(log, offset)])


class Updates:
    # Streaming writes requires literal slot indices and the ordinary LOG layout.
    supports_staging = True

    def __init__(self, rows, *, plans=None, reuse_bounds=True, cache_typed=True):
        self.reuse_bounds = reuse_bounds
        self.cache_typed = cache_typed
        self.plans = plans or {}
        self.rows = {r["name"]: _indexed_row(r) for r in rows}
        if len(self.rows) != len(rows):
            raise ValueError("ambiguous update labels")

    @property
    def names(self):
        return tuple(self.rows)

    def replay(self, mode):
        return [name for name, row in self.rows.items() if row["replay"] == mode]

    def emit(self, name, arm, emit, *, reject, done, event=None, stage=False, defer_inputs=False,
             retain_indexed=False, join=None, compact_debits=False, fuse_widths=False, quotient=None, size_keys=False,
             skip_label=None, invert_max=False):
        """A sequence begins at ACQUIRE. Its width checks belong to the lifted trace."""
        row = self.rows[name]
        if needs_sequence(row):
            arm(name)
            emit(address_checks(row["types"], reject))
            return _typed_effects(row, emit, reject, done, f"fault{self.names.index(name)}",
                                  reuse_bounds=self.reuse_bounds, cache=self.cache_typed)
        arm(name, address_checks(row["types"], reject, fuse=fuse_widths))
        if "probe" in row and "moveBase" in row:
            return _typed_effects(row, emit, reject, done, f"fault{self.names.index(name)}",
                                  reuse_bounds=self.reuse_bounds, cache=self.cache_typed)
        if retain_indexed and indexed_log(row):
            _indexed_log(row, emit, reject, done, event, join, compact_debits, quotient, size_keys, skip_label, invert_max)
            return
        if "pairBase" in row:
            faults = _pair_effects(row, emit, reject, f"fault{self.names.index(name)}")
            emit_effects(dict(row, tests=[], writes=[]), emit, reject, done, event)
            for fault in faults:
                emit(fault)
            return
        if "senderBase" in row:
            # Read dst after the debit so aliases still check available funds.
            # No call can observe the debit, and a failed credit rolls it back.
            for address, op in (("CALLER", "SUB!"), ("4 LOAD", "ADD!")):
                key = f"{address} {row['senderBase']} ADD"
                emit(f"36 LOAD {key} SLOAD {checked.GUARDS[op]} {reject} {key} SSTORE")
        emit_effects(row, emit, reject, done, event, stage=stage, defer_inputs=defer_inputs,
                     planned=self.plans.get(name))
