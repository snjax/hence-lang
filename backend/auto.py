"""Untrusted scheduler for straight-line scalar transitions from the Lean parser.

Guards and checked debits leave on the shared revert edge. All results are
computed before the first write. The validator must prove all word bounds,
including those relied on by optimizations, from the entry invariant.
"""
from collections import Counter
from scripts.auto_ast import Image, expr, rules
from backend import bucket
from backend.generate import OPS, push


def terms(x, sign=1):
    if x[0] in ("add", "sub"):
        yield from terms(x[1], sign)
        yield from terms(x[2], -sign if x[0] == "sub" else sign)
    else:
        yield x, sign


def infer(name, writes, invariants):
    """Isolate a scalar in an affine invariant and cancel equal terms.
    Equality is only a proposal. The kernel checks every invariant on the post-state."""
    target = ("scalar", name)
    for inv in invariants:
        if inv[0] != "eq":
            continue
        cs = Counter()
        for item, sign in terms(("sub", inv[1], inv[2])):
            cs[item] += sign
        if abs(cs[target]) != 1:
            continue
        # Invariant at exit minus invariant at entry. Unknowns in the
        # same equation require a different pivot.
        diff = Counter()
        for field, value in writes.items():
            k = ("scalar", field)
            if k == target or not cs[k]:
                continue
            if value is None:
                break
            for item, sign in terms(("sub", k, value)):
                diff[item] += sign * cs[k] * cs[target]
        else:
            y = target
            for op, direction in (("add", 1), ("sub", -1)):
                for x, coefficient in diff.items():
                    for _ in range(direction * coefficient):
                        y = op, y, x
            return y
    raise ValueError(f"no affine pivot for {name}")


def proven(check, guards):
    if check in guards:
        return True
    op, x, base = check
    return (op == "le" and x[0] == "add" and ("le", x[1], base) in guards
            and ("le", x[2], ("sub", base, x[1])) in guards)


def schedule(m, slots, denied, invariants):
    """Produce an initial candidate. Unproved domain conditions fail the build."""
    if set(m["inputs"]) - {"uint"} or len(m["inputs"]) > 7 or m["output"] not in ("unit", "uint"):
        raise ValueError("expected at most seven Nat arguments and an optional Nat return")
    checks, costs, writes = [], [], {}
    for op, name, x in rules(m["body"]):
        if op == "require":
            if writes:
                raise ValueError("put preconditions before writes")
            checks.append(x)
        elif op == "check":
            continue  # a discarded let still needs proof that it is total
        elif name in writes:
            raise ValueError("combine repeated writes to a scalar")
        elif op in ("assign", "unknown"):
            writes[name] = x
        else:
            start = ("scalar", name)
            if op == "debit":
                costs.append(("le", x, start))
            writes[name] = ("sub" if op == "debit" else "add", start, x)
    for name in writes:
        if writes[name] is None:
            writes[name] = infer(name, writes, invariants)
    code, stack = bytearray(), []

    def emit(*items):
        for v in items:
            if isinstance(v, int):
                code.extend(push(v))
            else:
                code.append(OPS[v])

    def compute(x):
        k = x[0]
        if x in stack[:16] and k != "lit":
            emit(f"DUP{stack.index(x)+1}")
        elif k == "lit":
            emit(x[1])
        elif k == "arg":
            emit(4 + 32*x[1], "LOAD")
        elif k == "scalar":
            emit(slots[x[1]], "SLOAD")
        else:
            compute(x[2])
            compute(x[1])
            emit({"add":"ADD", "sub":"SUB", "mul":"MUL", "div":"DIV",
                  "le":"GT", "lt":"LT", "eq":"EQ", "ne":"EQ"}[k])
            if k in ("le", "ne"):
                emit("ISZERO")
            del stack[:2]
        stack.insert(0, x)

    # Implicit debit checks occur after the static-write check in the DSL.
    # On static calls, failure must be exceptional even if underfunded.
    def guard(test, static_sensitive=False):
        if test[0] in ("le", "ne"):
            compute(test[2])
            compute(test[1])
            emit("GT" if test[0] == "le" else "EQ")
            del stack[:2]
        else:
            compute(test)
            emit("ISZERO")
            stack.pop(0)
        emit(denied if static_sensitive else 48, "JUMPI")

    for test in dict.fromkeys(checks):
        guard(test)
    implicit = [t for t in dict.fromkeys(costs) if not proven(t, checks)]
    for test in implicit:
        guard(test, True)
    if m["output"] != "unit":
        compute(expr(m["result"]))
    for x in reversed(writes.values()):
        compute(x)
    for name in writes:
        emit(slots[name], "SSTORE")
    if m["output"] == "unit":
        emit("STOP")
    else:
        emit(0, "STORE", 32, 0, "RETURN")
    return bytes(code)


def compile_ast(data):
    spec = data["ast"]["contract"]
    tags = data["selectors"]
    if not tags or len(set(tags)) != len(tags) or len(tags) != len(spec["methods"]):
        raise ValueError("expected distinct selectors")
    slots = {k: i for i, k in enumerate(spec["scalars"])}
    mode = bucket.choose(tags, False)
    code = bytearray(bucket.prefix(dict.fromkeys(tags, 0), None, mode))
    length = len(code)
    denied = len(code)
    if any(op == "debit" and not proven(("le", x, ("scalar", name)),
           [v for test, _, v in rules(m["body"]) if test == "require"])
           for m in spec["methods"] for op, name, x in rules(m["body"])):
        # SSTORE before REVERT rolls back, and is exceptional in static frames.
        code.extend(bytes.fromhex("5b5f5f555b5f5ffd"))
    invariants = [expr(i["holds"]["predicate"]) for i in spec["invariants"] if "holds" in i]
    entries, starts = [], []
    for m in spec["methods"]:
        entries.append(len(code))
        code.extend(bytes.fromhex("5b5034"))
        if m["inputs"]:
            code.extend(bytes((0x60, 4+32*len(m["inputs"]), 0x36, 0x10, 0x17)))
        code.extend(bytes.fromhex("603057"))
        starts.append(len(code))
        code.extend(schedule(m, slots, denied, invariants))
    code[:length] = bucket.prefix(dict(zip(tags, entries)), None, mode)
    return Image(bytes(code), slots, mode, entries, starts)
