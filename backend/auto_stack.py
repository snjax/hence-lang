"""Untrusted bounded stack planner for the scalar backend.

A program point is either a guard or the final group of writes. Before
crossing a guard, only its own subexpressions may be evaluated. This keeps
both the order of failures and the order in which bounds become provable.
The checker reconstructs actual stack values directly from the bytes.
"""
from collections import Counter
from functools import lru_cache
from heapq import heappush, heappop
from itertools import count, permutations

from backend.generate import push

BUDGET = 32768
LIMIT = 5
ARITH = {"add": (1, 3), "sub": (3, 3), "mul": (2, 5), "div": (4, 5)}
# Condition for throwing, with arguments in either stack order.
FAIL = {"le": (b"\x11", b"\x10"), "ne": (b"\x14", b"\x14"),
        "lt": (b"\x10\x15", b"\x11\x15"), "eq": (b"\x14\x15", b"\x14\x15")}


def fold(x, guards):
    """Reuse an already checked remainder in a split debit."""
    if x[0] == "sub" and x[2][0] == "add":
        base = x[1]
        _, a, b = x[2]
        rem = "sub", base, a
        if ("le", a, base) in guards and ("le", b, rem) in guards:
            return "sub", rem, b
    return x


def nodes(x):
    yield x
    if len(x) == 3:
        yield from nodes(x[1])
        yield from nodes(x[2])


def leaf(x, slots):
    k, v = x
    if k == "lit":
        return push(v), (2 if v == 0 else 3)
    if k == "arg":
        return push(4 + 32*v) + b"\x35", 6
    # The extra cold charge occurs once per distinct field for every plan.
    i = slots[v]
    return push(i) + b"\x54", (102 if i == 0 else 103)


def score(data, gas):
    # Prefer shorter bytecode at equal gas, and one byte over a one-gas saving.
    return gas + 2 * len(data)


@lru_cache(maxsize=64)
def search(layout, tests, writes, answer):
    """Return interleaved instruction bytes and guard markers, or fall back."""
    if len(writes) > 3 or len(tests) > 4:
        return None
    slots = dict(layout)
    done = len(tests)
    stages = [x[1:] for x, _ in tests] + [tuple(x for _, x in writes) + answer]
    parts = [Counter(v for x in stage for v in nodes(x)) for stage in stages]
    allowed = {"scalar", "arg", "lit", *ARITH}
    if (sum(map(len, parts)) > 32 or any(x[0] not in FAIL for x, _ in tests)
            or any(x[0] not in allowed or (x[0] == "scalar" and x[1] not in slots)
                   for group in parts for x in group)):
        return None
    # All values are computed before the first SSTORE. Distinct writes can
    # then consume the stack in any order without further state reads.
    ends = {}
    for order in permutations(writes):
        ends[tuple(x for _, x in order) + answer] = b"".join(
            push(slots[k]) + b"\x55" for k, _ in order) + (
            bytes.fromhex("5f52595ff3") if answer else b"\x00")
    costs, loads = {}, []
    remaining = [sum(parts[i:], Counter()) for i in range(done+1)]
    for group in parts:
        choices = []
        for x in group:
            if len(x) == 2:
                op, gas = leaf(x, slots)
                costs[x] = score(op, gas)
                choices.append((x, op))
            else:
                costs[x] = ARITH[x[0]][1] + 2
        loads.append(choices)

    def estimate(i, stack):
        # Charge each missing DAG node once, then the cheaper of a duplicate
        # and a fresh instruction for every extra use. Ignore SWAP and guards.
        used = {}
        def need(x):
            n = used.get(x, 0)
            used[x] = 1 + n
            if n < stack.count(x):
                return 0
            if n:
                return min(costs[x], 5)
            return costs[x] + (0 if len(x) == 2 else need(x[1]) + need(x[2]))
        return sum(need(x) for stage in stages[i:] for x in stage)

    queue, best, serial = [], {}, count()

    def offer(fee, i, stack, path, penalty):
        key = i, stack
        if (fee, penalty) >= best.get(key, (10**9, 0)):
            return
        best[key] = fee, penalty
        heappush(queue, (fee + estimate(i, stack), penalty, next(serial), fee, i, stack, path))

    offer(0, 0, (), (), 0)
    for _ in range(BUDGET):
        if not queue:
            break
        _, penalty, _, paid, i, s, path = heappop(queue)
        if best[i, s] != (paid, penalty):
            continue
        if i == done:
            end = ends.get(s[:len(writes)+len(answer)])
            if end is not None:
                return path + (end,)
        elif len(s) >= 2:
            (k, a, b), debit = tests[i]
            if s[:2] == (a, b) or s[:2] == (b, a):
                cond = FAIL[k][s[:2] != (a, b)]
                warm = slots[s[2][1]] if len(s) >= 3 and s[2][0] == "scalar" else None
                offer(paid, i+1, s[2:], path + (cond, (debit, warm)),
                      penalty + (debit and warm is None))
        if len(s) < LIMIT:
            for x, op in loads[i]:
                if x not in s or (x == ("lit", 0) and s.count(x) < remaining[i][x]):
                    offer(paid + costs[x], i, (x,) + s, path + (op,), penalty)
            for n, x in enumerate(s):
                if s.index(x) == n and s.count(x) < min(3, remaining[i][x]):
                    offer(paid + 5, i, (x,) + s, path + (bytes([0x80+n]),), penalty)
        for n in range(1, len(s)):
            if s[n] != s[0]:
                t = (s[n],) + s[1:n] + (s[0],) + s[n+1:]
                offer(paid + 5, i, t, path + (bytes([0x8f+n]),), penalty)
        if len(s) >= 2:
            for k, (op, gas) in ARITH.items():
                x = k, s[0], s[1]
                if x not in parts[i] and k == "add":
                    x = k, s[1], s[0]
                if x in parts[i]:
                    offer(paid + gas + 2, i, (x,) + s[2:], path + (bytes([op]),), penalty)
    return None


def plan(slots, checks, implicit, writes, answers, denied, reject, debit_heads):
    tests = tuple((x, x in implicit) for x in checks + implicit)
    seq = search(tuple(slots.items()), tests, tuple((k, fold(v, checks)) for k, v in writes.items()),
                 tuple(fold(v, checks) for v in answers))
    if seq is None:
        return None
    code = bytearray()
    for op in seq:
        if isinstance(op, bytes):
            code.extend(op)
        else:
            debit, warm = op
            if debit and debit_heads is not None:
                debit_heads.add(warm)
            code.extend(push(denied if debit else reject))
            code.append(0x57)
    return bytes(code)
