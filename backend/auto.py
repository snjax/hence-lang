"""Untrusted scheduler for straight-line scalar transitions from the Lean parser.

Guards with reasons leave through separate error encoders. Empty guards
and checked debits use shared exits. After the guards, independent updates
may be stored once their old values are dead. The validator proves all word
bounds and the equivalence to simultaneous updates from the entry invariant.
"""
from collections import Counter
from scripts.auto_ast import Image, expr, initial, rules
from backend import bucket, auto_compact, auto_stack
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


def positive(x, premises):
    if x[0] == "lit":
        return x[1] > 0
    if ("lt", ("lit", 0), x) in premises:
        return True
    if x[0] == "mul":
        return all(positive(t, premises) for t in x[1:])
    if x[0] == "add":
        return any(positive(t, premises) for t in x[1:])
    return False


def smaller_share(check, premises):
    """Recognize a positive denominator summand without a solver."""
    op, expense, base = check
    if op != "le" or expense[0] != "div" or not positive(base, premises):
        return False
    _, num, denominator = expense
    if num[0] != "mul" or denominator[0] != "add":
        return False
    a, b = num[1:]
    if a == base:
        a, b = b, a
    c, d = denominator[1:]
    if a == d:
        c, d = d, c
    return b == base and a == c and positive(d, premises)


def proven(check, guards):
    if check in guards:
        return True
    op, x, base = check
    return (op == "le" and x[0] == "add" and ("le", x[1], base) in guards
            and ("le", x[2], ("sub", base, x[1])) in guards)


def project(spec, invariants):
    """Solve independent, unit-coefficient pivots in the state decoder.
    Restrict storage elimination to implicit assignments and never remove
    the only write of a method (that would change STATICCALL behaviour)."""
    fixed = set(dict(initial(spec)))
    groups = []
    choices = set()
    for m in spec["methods"]:
        writes = set()
        for op, key, _ in rules(m["body"]):
            if op != "require" and key is not None:
                writes.add(key)
                (choices if op == "unknown" else fixed).add(key)
        if writes:
            groups.append(writes)
    result = {}
    for eq in invariants:
        if eq[0] != "eq":
            continue
        summands = list(terms(("sub", eq[1], eq[2])))
        if any(x[0] not in ("scalar", "lit") for x, _ in summands):
            continue
        fields = {x[1] for x, _ in summands if x[0] == "scalar"}
        if fields.intersection(result):
            continue
        for name in sorted(fields & choices - fixed):
            k = ("scalar", name)
            sign = sum(v for x, v in summands if x == k)
            if abs(sign) != 1 or any(g - result.keys() == {name} for g in groups):
                continue
            def side(direction):
                xs = [x for x, v in summands if x != k and v * sign == direction]
                if not xs:
                    return ("lit", 0)
                t = xs[0]
                for x in xs[1:]:
                    t = ("add", t, x)
                return t
            result[name] = ("sub", side(-1), side(1))
            fixed.update(fields)
            break
    return result


def schedule(m, slots, denied, invariants, reject, derived, needed=None, *, debit_heads=None,
             failures=None):
    """Produce an initial candidate. Unproved domain conditions fail the build."""
    if set(m["inputs"]) - {"uint"} or len(m["inputs"]) > 7 or m["output"] not in ("unit", "uint"):
        raise ValueError("expected at most seven Nat arguments and an optional Nat return")
    checks, costs, writes = [], [], {}
    reasons, edges = {}, []
    for op, name, x in rules(m["body"]):
        if op == "require":
            if writes:
                raise ValueError("put preconditions before writes")
            checks.append(x)
            reasons.setdefault(x, name)  # the first failure wins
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
    for name in derived:
        writes.pop(name, None)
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
        elif k in ("lit", "addr", "boolean"):
            emit(int(x[1]))
        elif k == "sender":
            emit("CALLER")
        elif k == "arg":
            emit(4 + 32*x[1], "LOAD")
        elif k == "scalar":
            if x[1] in derived:
                compute(derived[x[1]])
                stack[0] = x
                return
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
        if static_sensitive and debit_heads is not None:
            k = stack[0] if stack else None
            debit_heads.add(slots.get(k[1]) if k and k[0] == "scalar" else None)
        reason = None if static_sensitive else reasons.get(test)
        if reason is not None:
            edges.append((len(code)+1, stack[:], reason))
            emit(256, "JUMPI")  # PUSH2, relocated after final layout
        else:
            emit(denied if static_sensitive else reject, "JUMPI")

    implicit = ([t for t in dict.fromkeys(costs) if not proven(t, checks)]
                if needed is None else needed)
    checks = list(dict.fromkeys(checks))
    answers = [] if m["output"] == "unit" else [expr(m["result"])]
    outputs = answers + list(reversed(writes.values()))

    if not any(reasons.values()):
        planned = auto_stack.plan(slots, checks, implicit, writes, answers, denied, reject, debit_heads)
        if planned is not None:
            return planned

    def leaves(x):
        if x[0] in ("scalar", "arg"):
            yield x
        elif len(x) == 3:
            yield from leaves(x[2])
            yield from leaves(x[1])

    # Cache repeated loads on the stack only when their first consumer is
    # reached. An earlier rejection must not pay for any later cold read.
    uses = Counter(k for x in checks + implicit + list(dict.fromkeys(outputs)) for k in leaves(x))

    def cache(roots):
        for root in roots:
            for k in leaves(root):
                if uses[k] >= (2 if k[0] == "scalar" else 3) and k not in stack and len(stack) < 10:
                    compute(k)

    for test in checks + implicit:
        cache([test])
        guard(test, test in implicit)
    cache(outputs)
    for x in outputs:
        compute(x)
    for name in writes:
        emit(slots[name], "SSTORE")
    if m["output"] == "unit":
        emit("STOP")
    else:
        emit(0, "STORE", "MSIZE", 0, "RETURN")
    trunk = bytes(code)
    if failures is not None:
        for position, live, reason in edges:
            # A rejected guard owns its copy of the current stack. No
            # payload read or arithmetic is hoisted onto the success path.
            stack[:] = live
            code.clear()
            emit("DEST")
            for arg in reversed(reason.args):
                compute(arg)
            failures.append((position, bytes(code), reason))
    elif edges and debit_heads is None:
        raise ValueError("typed guards require relocation")
    return trunk


def link_errors(image, handlers, tags):
    code, positions = bytearray(image.runtime), {}
    for pc, failures in zip(image.starts, handlers):
        for position, prologue, why in failures:
            n = len(why.args)
            tag = tags[why.name]
            # PUSH4 tag, append all words, skip the 28 selector pad bytes.
            pad = (prologue + b"\x63" + tag.to_bytes(4, "big")
                   + b"\x59\x52" * (n+1) + push(4+32*n) + push(28) + b"\xfd")
            if pad not in positions:
                positions[pad] = len(code)
                code.extend(pad)
            offset = pc + position
            code[offset:offset+2] = positions[pad].to_bytes(2, "big")
    image.runtime = bytes(code)
    return image


def prefix(tags, entries, mode):
    if mode == "linear":
        return bytes.fromhex("5f3560e01c") + b"".join(
            bucket.branch(t, p) for t, p in zip(tags, entries)) + bucket.refusal(None)
    return bucket.prefix(dict(zip(tags, entries)), None, mode)


def allocate(spec, invariants, compact, pinned):
    """Keep physical slots by field name. This proposes a layout, not an upgrade proof."""
    derived = project(spec, invariants) if compact else {}
    if not isinstance(pinned, dict) or not set(pinned) <= set(spec["scalars"]):
        raise ValueError("an earlier physical field is missing")
    if (any(type(k) is not int or not 0 <= k < 256 for k in pinned.values())
            or len(set(pinned.values())) != len(pinned)):
        raise ValueError("invalid fixed slots")
    derived = {k: v for k, v in derived.items() if k not in pinned}
    free = iter(i for i in range(256) if i not in pinned.values())
    slots = {}
    for name in spec["scalars"]:
        if name in pinned:
            slots[name] = pinned[name]
        elif name not in derived:
            i = next(free, None)
            if i is None:
                raise ValueError("no free scalar slots")
            slots[name] = i
    return slots, derived


def compile_ast(data, *, router=None, compact=True, smt=None, pinned=None):
    spec = data["ast"]["contract"]
    tags = data["selectors"]
    errors = dict(zip((e["name"] for e in spec.get("errors", [])), data.get("errorTags", []), strict=True))
    if len(set(errors.values())) != len(errors):
        raise ValueError("expected distinct error selectors")
    if not tags or len(set(tags)) != len(tags) or len(tags) != len(spec["methods"]):
        raise ValueError("expected distinct selectors")
    invariants = [expr(i["holds"]["predicate"]) for i in spec["invariants"] if "holds" in i]
    slots, derived = allocate(spec, invariants, compact, {} if pinned is None else pinned)
    skip = None
    if smt is not None:
        from backend.auto_guards import redundant
        skip = redundant(smt, invariants)
    tests = []
    for m in spec["methods"]:
        items = list(rules(m["body"]))
        checks = tuple(x for op, _, x in items if op == "require")
        costs = [("le", x, ("scalar", k)) for op, k, x in items if op == "debit"]
        tests.append([t for t in dict.fromkeys(costs) if not proven(t, checks)
                      and not (skip(t, checks) if skip else smaller_share(t, (*invariants, *checks)))])
    # On overdraw, a static call must still fail exceptionally. Check for
    # a warm slot whose old value is already at the top of every incoming
    # stack. Otherwise emit a zero-length LOG0. Neither change can survive
    # the following REVERT. The replay proves warmth and equality on each edge.
    heads = set()
    for m, needed in zip(spec["methods"], tests):
        if needed:
            schedule(m, slots, 1, invariants, 1, derived, needed, debit_heads=heads)
    denial = b""
    if len(heads) == 1 and None not in heads:
        denial = b"\x5b" + push(next(iter(heads))) + b"\x55"
    elif heads:
        denial = bytes.fromhex("5b5f5fa0")
    methods = spec["methods"]
    handlers = [[] for _ in methods]

    def body(k, denied, reject):
        handlers[k].clear()
        return schedule(methods[k], slots, denied, invariants, reject, derived, tests[k],
                        failures=handlers[k])

    def linked(code, mode, entries, starts):
        # Legacy EVM code fetches STOP at end of code. Drop only the final
        # unit handler's explicit STOP, never a payload or an immediate.
        tail = methods[starts.index(max(starts))]
        if (not any(handlers) and tail["output"] == "unit" and code.endswith(b"\x55\x00")
                and not any("emit" in r["clause"] for r in tail["body"])):
            code = code[:-1]
        return link_errors(Image(code, slots, mode, entries, starts, derived), handlers, errors)

    if router in ("compact", "fused") or (router is None and len(tags) <= 3):
        try:
            mode = router or "fused"
            # Prefer nonpayable writes before reads in the comparison chain.
            # Preserve the final arm and index entries by source position.
            last = len(tags) - 1
            order = sorted(range(last), key=lambda k: methods[k]["mutability"] != "nonpayable")
            code, entries, starts = auto_compact.make(
                tags, [len(m["inputs"]) for m in methods], body, denied=denial,
                order=order+[last], fused=mode == "fused", masked=mode == "fused")
            return linked(code, mode, entries, starts)
        except ValueError:
            if router is not None:
                raise
    # Compare the average price of 11 + 22*k for a chain with a bucket hit.
    # A trailing zero requires a length check before accepting the selector.
    linear = len(tags) <= 3 or any(t % 256 == 0 for t in tags)
    mode = router or ("linear" if linear else bucket.choose(tags, False))
    if mode == "linear" and len(tags) > 8:
        raise ValueError("short dispatcher supports up to eight selectors")
    code = bytearray(prefix(tags, [0]*len(tags), mode))
    reject = len(code) - 4 if mode == "linear" else 48
    length = len(code)
    denied = len(code)
    if denial:
        code.extend(denial + bytes.fromhex("5b5f5ffd"))
    entries, starts = [], []
    for k, (tag, m) in enumerate(zip(tags, methods)):
        entries.append(len(code))
        if tag % 256 == 0:
            code.extend(bytes((0x5b, 0x60, 4+32*len(m["inputs"]), 0x36, 0x10, 0x34,
                               0x17, 0x61, 0, reject, 0x57, 0x50)))
        else:
            code.extend(bytes.fromhex("5b5034"))
            if m["inputs"]:
                code.extend(bytes((0x60, 4+32*len(m["inputs"]), 0x36, 0x10, 0x17)))
            code.extend(bytes((0x60, reject, 0x57)))
        starts.append(len(code))
        code.extend(body(k, denied, reject))
    code[:length] = prefix(tags, entries, mode)
    return linked(bytes(code), mode, entries, starts)
