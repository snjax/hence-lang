"""Untrusted bounded stack planner for the scalar backend.

A program point is either a guard or a set of pending writes. Before
crossing a guard, only its own subexpressions may be evaluated. This keeps
both the order of failures and the order in which bounds become provable.
The checker reconstructs actual stack values directly from the bytes.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from heapq import heappush, heappop
from itertools import count, pairwise, permutations

from backend.generate import push

BUDGET = 32768
LIMIT = 5
MAX_OUTPUTS = 8
MAX_TESTS = 4
ARITH = {"add": (1, 3), "sub": (3, 3), "mul": (2, 5), "div": (4, 5), "mod": (6, 5),
         "mask": (0x16, 3), "shl": (0x1b, 3), "shr": (0x1c, 3)}
# [y, x] -> x * ((MAX / x) < y). A zero divisor annihilates the flag.
PRODUCT = b"\x81\x5f\x19\x04\x10\x02"
# Condition for throwing, with arguments in either stack order.
FAIL = {"le": (b"\x11", b"\x10"), "ne": (b"\x14", b"\x14"),
        "lt": (b"\x10\x15", b"\x11\x15"), "eq": (b"\x14\x15", b"\x14\x15"),
        "nonzero": (b"\x15",), "zero": (b"",), "product": (PRODUCT, PRODUCT)}


def remainder(x, product):
    """x - floor(x/d)*d. MOD with a zero divisor would return zero,
    whereas Nat subtraction in the unfused expression can return x."""
    if product[0] != "mul":
        return None
    _, a, b = product
    for quotient, d in ((a, b), (b, a)):
        if d[0] == "lit" and 0 < d[1] < 2**256 and quotient == ("div", x, d):
            return "mod", x, d
    return None


def condition(x):
    """Unsigned and Nat positivity both reject exactly zero."""
    if x[0] == "le" and x[1][0] == "mul" and x[2] in (("lit", 2**256-1), ("masklit", 2**256-1)):
        return "product", *x[1][1:]
    if x[0] in ("eq", "ne"):
        rem = remainder(x[1], x[2]) or remainder(x[2], x[1])
        if rem:
            return ("zero" if x[0] == "eq" else "nonzero"), rem
    if x[0] in ("lt", "ne") and x[1] == ("lit", 0):
        return "nonzero", x[2]
    if x[0] == "ne" and x[2] == ("lit", 0):
        return "nonzero", x[1]
    return x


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


@dataclass(frozen=True)
class FieldSlot:
    bank: int
    owner: tuple


def slot_address(slots, key):
    """Emit a physical key without consuming any live stack operands."""
    slot = slots.get(key)
    if isinstance(slot, int):
        return push(slot), (2 if slot == 0 else 3)
    if not isinstance(slot, FieldSlot):
        raise ValueError(f"undeclared slot or invalid field owner: {key}")
    # The method layout admits only CALLER and screened address arguments.
    # With a nonzero bank, these intervals are disjoint from scalar slots.
    owner, gas = leaf(slot.owner, slots)
    return push(slot.bank) + b"\x60\xa0\x1b" + owner + b"\x01", gas + 12


def stack_depths(code, entry):
    """Live words before each instruction on the fallthrough path."""
    depths, pc, depth = {}, 0, entry
    while pc < len(code):
        depths[pc] = depth
        op = code[pc]
        if ((0x80 <= op <= 0x8f and op-0x80 >= depth)
                or (0x90 <= op <= 0x9f and op-0x8f >= depth)):
            return {}
        if 0x5f <= op <= 0x8f or op == 0x33:  # PUSH, DUP, CALLER
            depth += 1
        elif op in (1, 2, 3, 4, 6, 0x10, 0x11, 0x14, 0x16, 0x17, 0x1b, 0x1c, 0x50):
            depth -= 1
        elif op in (0x55, 0x57):
            depth -= 2
        elif op not in (0x15, 0x19, 0x35, 0x54) and not 0x90 <= op <= 0x9f:
            return {}
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
        if depth < 0 or pc > len(code):
            return {}
    depths[pc] = depth
    return depths


def keep_debit_key(code, slots, key):
    """A shared debit prefix leaves exactly the entry balance on every arm."""
    addr, _ = slot_address(slots, key)
    if code.startswith(addr + b"\x54") and stack_depths(code, 0).get(len(code)) == 1:
        return addr + b"\x80" + code[len(addr):], (addr,)
    return code, ()


def reuse_keys(code, edges, slots, writes, entry, inherited=()):
    """Keep computed field addresses beneath the live stack for read/modify/write.

    The planner chooses the order of loads, arithmetic and writes. Its entire
    live stack stays at the same DUP/SWAP offsets, including on typed exits.
    Only pure key arithmetic can move, within one guard segment. Never cache
    a storage value or infer that different symbolic owners are distinct.
    """
    keys = [slot_address(slots, k) for k in writes if isinstance(slots.get(k), FieldSlot)]
    if not keys:
        return
    # Locate key calculations at instruction boundaries, skipping PUSH data.
    # Anchor a new key where the fewest live words need rotating above it.
    depths = stack_depths(code, entry)
    anchor, accesses = (entry, 0), {}
    for pc, live in depths.items():
        if pc == len(code):
            break
        op = code[pc]
        if live < anchor[0]:
            anchor = live, pc
        if op == 0x57:
            anchor = depths[pc+1], pc+1
        if op == 0x60:
            for addr, gas in keys:
                end = pc + len(addr)
                if end < len(code) and code.startswith(addr, pc) and code[end] in (0x54, 0x55):
                    accesses.setdefault((addr, gas), []).append((pc, live, anchor))

    inserts, copies = {}, {}
    for (addr, gas), uses in accesses.items():
        if addr not in inherited:
            d, start = uses[0][2]
            # A rotation uses one SWAP per live word. Each copy uses one DUP.
            n = len(uses)
            cost = d + n
            if d > 16 or 3 * cost >= gas * (n-1) or cost >= len(addr) * (n-1):
                continue
            inserts.setdefault(start, []).append((addr, d))
        for at, live, _ in uses:
            copies[at] = addr, live
    if not copies:
        return

    out, positions, saved = bytearray(), {}, list(inherited)
    end = 0
    for pc, nxt in pairwise(depths):
        if pc < end:
            continue
        for addr, d in inserts.get(pc, ()):
            out.extend(addr)
            out.extend(range(0x8f+d, 0x8f, -1))  # SWAPd ... SWAP1
            saved.insert(0, addr)
        if pc in copies:
            addr, live = copies[pc]
            offset = live + saved.index(addr)
            if offset >= 16:
                return
            out.append(0x80+offset)
            end = pc + len(addr)
        else:
            positions[pc] = len(out)
            out.extend(code[pc:nxt])
    edges[:] = [(positions[pos-1]+1, live, reason) for pos, live, reason in edges]
    code[:] = out


def static_head(slots, live):
    """Only a fixed key may feed the common warm SSTORE denial path."""
    slot = slots.get(live[0][1]) if live and live[0][0] == "scalar" else None
    return slot if isinstance(slot, int) else None


def family(key):
    # Distinct symbolic owners may coincide at runtime. Once a field is
    # written only saved entry values can satisfy reads within that bank.
    return key[:2] if isinstance(key, tuple) else key


def leaf(x, slots):
    k, v = x
    if k == "masklit":
        # PUSH0 NOT gives the full mask. A single shift trims the excess.
        n = 256 - v.bit_length()
        return (b"\x5f\x19" + push(n) + b"\x1c", 11) if n else (b"\x5f\x19", 5)
    if k in ("lit", "bits"):
        return push(v), (2 if v == 0 else 3)
    if k == "arg":
        return push(4 + 32*v) + b"\x35", 6
    if k == "sender":
        return b"\x33", 2
    # The extra cold charge occurs once per distinct field for every plan.
    code, gas = slot_address(slots, v)
    return code + b"\x54", gas + 100


def score(data, gas):
    # Prefer shorter bytecode at equal gas, and one byte over a one-gas saving.
    return gas + 2 * len(data)


@lru_cache(maxsize=64)
def search(layout, tests, writes, answer, typed, entry=()):
    """Return interleaved instruction bytes and guard markers, or fall back."""
    if len(writes) > 3 or len(tests) > MAX_TESTS or len(answer) > MAX_OUTPUTS:
        return None
    split = _search(layout, tests, writes, answer, typed, False, entry)
    if not any(not a[1] and not b[1] and i not in typed and i+1 not in typed
               for i, (a, b) in enumerate(zip(tests, tests[1:]))):
        return split[2] if split else None
    # Compute a split baseline independently. Adding choices to the bounded
    # search may exhaust its budget or change which candidate it finds first.
    # Compare successful paths by actual emitted cost including branches.
    fused = _search(layout, tests, writes, answer, typed, True, entry)
    feasible = [r for r in (split, fused) if r is not None]
    return min(feasible, key=lambda r: r[:2])[2] if feasible else None


def _search(layout, tests, writes, answer, typed, allow_join, entry):
    slots = dict(layout)
    done = len(tests)
    # Large logs can keep more than LIMIT words alive immediately before
    # SSTORE. Widen this terminal stage only, bounded by MAX_OUTPUTS.
    width = min(MAX_OUTPUTS, max(LIMIT, len(answer) + len(writes)))
    # Stages start with linear guards. At done + mask, bit k records
    # whether write k has already consumed its value from the stack.
    pending = [tuple(w for n, w in enumerate(writes) if not (mask >> n) & 1)
               for mask in range(1 << len(writes))]
    stages = [x[1:] for x, _ in tests] + [
        tuple(x for _, x in todo) + answer for todo in pending]
    parts = [Counter(v for x in stage for v in nodes(x)) for stage in stages]
    allowed = {"scalar", "arg", "lit", "bits", "masklit", "sender", *ARITH}
    if (sum(map(len, parts[:done+1])) > 32 or any(x[0] not in FAIL for x, _ in tests)
            or any(x[0] not in allowed or (x[0] == "scalar" and x[1] not in slots)
                   for group in parts for x in group)):
        return None
    # Every path stores the same words once. Their fixed charge can be
    # ignored by the search. Entry may already hold the new value. Let the
    # suffix reuse it after SSTORE, but forbid all new reads of overwritten
    # slots. Values on the stack retain their original meanings.
    endings, stores = {}, {}
    def store(key):
        return slot_address(slots, key)[0] + b"\x55"
    for mask, todo in enumerate(pending):
        i = done + mask
        endings[i] = {tuple(x for _, x in order) + answer:
                      b"".join(store(k) for k, _ in order)
                      for order in permutations(todo)}
        stores[i] = {}
        for n, (key, x) in enumerate(writes):
            if (mask >> n) & 1:
                continue
            j = i + (1 << n)
            if x in entry or ("scalar", key) not in parts[j]:
                stores[i].setdefault(x, []).append((j, store(key)))
    costs, loads = {}, []
    todo = [stages[i:done+1] if i < done else [stages[i]] for i in range(len(stages))]
    remaining = [sum(parts[i:done+1], Counter()) for i in range(done)] + parts[done:]
    for i, group in enumerate(parts):
        choices = []
        written = {family(key) for n, (key, _) in enumerate(writes)
                   if i >= done and ((i-done) >> n) & 1}
        for x in group:
            if len(x) == 2:
                op, gas = leaf(x, slots)
                costs[x] = score(op, gas)
                if x[0] != "scalar" or family(x[1]) not in written:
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
            # A full-word complement consumes one operand. Charging for
            # PUSH32 here hides cheaper DUP / NOT paths from the search.
            if x[0] == "sub" and x[1] == ("lit", 2**256 - 1):
                return costs[x] + need(x[2])
            return costs[x] + (0 if len(x) == 2 else need(x[1]) + need(x[2]))
        return sum(need(x) for stage in todo[i] for x in stage)

    # Two empty failures can share JUMPI. Keep the earlier flag live if
    # doing so is cheaper than a second branch. A later test may not demand
    # an additional cold read on the first test's rejection path.
    join = [allow_join and i+1 < done and i not in typed and i+1 not in typed
            and not tests[i][1] and not tests[i+1][1]
            and tests[i][0][0] != "product" and tests[i+1][0][0] != "product"
            and not any(t[0] == "scalar" and t not in parts[i] for t in parts[i+1])
            for i in range(done)]
    jump, merge = score(b"\x60\x01\x57", 13), score(b"\x17", 3)
    branches = [0] * (len(stages)+1)
    for i in reversed(range(done)):
        branches[i] = jump + (merge + branches[i+2] if join[i] else branches[i+1])

    queue, best, serial = [], {}, count()

    def offer(fee, i, stack, path, penalty):
        key = i, stack
        if (fee, penalty) >= best.get(key, (10**9, 0)):
            return
        best[key] = fee, penalty
        rest = jump + merge + branches[i+1] if ("guard", i-1) in stack else branches[i]
        heappush(queue, (fee + rest + estimate(i, stack), penalty, next(serial), fee, i, stack, path))

    # The branch predicate may have kept entry values below its flag.
    # Their reads have already been paid on every incoming path.
    offer(0, 0, entry, (), 0)
    for _ in range(BUDGET):
        if not queue:
            break
        _, penalty, _, paid, i, s, path = heappop(queue)
        if best[i, s] != (paid, penalty):
            continue
        if i >= done:
            end = endings[i].get(s[:len(stages[i])])
            if end is not None:
                # Charged operations differ across candidates. Every guard's
                # comparison, store (including key) and return is common.
                return paid, penalty, path + (end,)
            if s:
                for j, op in stores[i].get(s[0], ()):
                    offer(paid, j, s[1:], path + (op,), penalty)
        elif s:
            predicate, debit = tests[i]
            args = predicate[1:]
            before, live = s[:len(args)], s[len(args):]
            if before == args or before == args[::-1]:
                cond = FAIL[predicate[0]][before != args]
                pending = ("guard", i-1)
                if pending in s:
                    if live[0] == pending:
                        offer(paid+jump+merge, i+1, live[1:], path + (cond, b"\x17", (i, live[1:])), penalty)
                else:
                    warm = live and live[0][0] == "scalar"
                    offer(paid+jump, i+1, live, path + (cond, (i, live)), penalty + (debit and not warm))
                    if join[i]:
                        offer(paid, i+1, (("guard", i),) + live, path + (cond,), penalty+1)
        if len(s) < (width if i >= done else LIMIT + int(("guard", i-1) in s)):
            for x, op in loads[i]:
                if x not in s or (costs[x] < 5 and s.count(x) < remaining[i][x]):
                    offer(paid + costs[x], i, (x,) + s, path + (op,), penalty)
            for n, x in enumerate(s):
                if s.index(x) == n and s.count(x) < min(max(3, len(answer)), remaining[i][x]):
                    offer(paid + 5, i, (x,) + s, path + (bytes([0x80+n]),), penalty)
        for n in range(1, len(s)):
            if s[n] != s[0]:
                t = (s[n],) + s[1:n] + (s[0],) + s[n+1:]
                offer(paid + 5, i, t, path + (bytes([0x8f+n]),), penalty)
        if s and (x := ("sub", ("lit", 2**256 - 1), s[0])) in parts[i]:
            offer(paid + 5, i, (x,) + s[1:], path + (b"\x19",), penalty)
        if len(s) >= 2:
            for k, (op, gas) in ARITH.items():
                x = k, s[0], s[1]
                if x not in parts[i] and k in ("add", "mask"):
                    x = k, s[1], s[0]
                if x in parts[i]:
                    offer(paid + gas + 2, i, (x,) + s[2:], path + (bytes([op]),), penalty)
    return None


def wide_radices(outputs):
    """Candidates for replacing division by a fixed binary shift.

    A shift count fits PUSH1. Start where a divisor would need PUSH2,
    including expressions without a matching MOD. The scheduler compares
    complete plans, keeping DIV when the divisor is cheaper to reuse.
    """
    return {v[2][1] for expr in outputs for v in nodes(expr)
            if v[0] == "div" and v[2][0] == "lit"
            and 256 <= v[2][1] < 2**256 and v[2][1].bit_count() == 1}


def binary_bounds(checks):
    """High-bit tests for narrow calldata and sums proved safe by earlier guards."""
    result = {}
    for test in checks:
        if (len(test) == 3 and test[0] in ("le", "lt")
                and test[1][0] in ("arg", "add") and test[2][0] == "lit"):
            radix = test[2][1] + (test[0] == "le")
            if 256 <= radix < 2**256 and radix.bit_count() == 1:
                result[test] = radix.bit_length() - 1
    return result


def plan(slots, checks, implicit, writes, answers, denied, reject, debit_heads, *, fields=(),
         reasons=None, edges=None, entry=(), facts=(), derived=None, wide=(), compact_masks=True, shifts=None):
    """Leave the entire suffix in consumption order, with logs above the return.

    A field expression depends on entry storage even when its event is
    declared after a write. A changed slot cannot be reloaded in the suffix.
    """
    packed = any(t[0] == "mod" and t[1][0] == "word" for t in (derived or {}).values())

    def literal(n):
        compact = packed or (compact_masks and n + 1 in wide)
        if compact and 48 <= n.bit_length() <= 256 and (n + 1).bit_count() == 1:
            return "masklit", n
        return "lit", n

    def power(t):
        return t[0] == "lit" and 1 < t[1] < 2**256 and t[1].bit_count() == 1

    # A pair of independent unsigned argument bounds can share JUMPI.
    # Keep both shifted flags as raw words until their OR is tested.
    pair = {}
    if wide and len(checks) == 2 and not implicit:
        pair = binary_bounds(t for t in checks if len(t) == 3 and t[1][0] == "arg")

    def physical(term):
        # Layout expressions refer only to physical slots. Expose their
        # shared leaves to both load reuse and the old-value liveness check.
        if derived and term[0] == "scalar" and term[1] in derived:
            return physical(derived[term[1]])
        if term[0] == "word":
            return "scalar", term[1]
        if term[0] == "lit":
            return literal(term[1])
        if len(term) == 3:
            a, b = physical(term[1]), physical(term[2])
            # x < 2^n iff the upper bits vanish. For x <= mask use a
            # local shift count so a rejected call pays no extra DUP.
            if shifts and term in shifts:
                return "zero", ("shr", ("bits", shifts[term]), a)
            if len(pair) == 2 and term in pair:
                return "zero", ("shr", ("lit", pair[term]), a)
            if wide and term[2][0] == "lit" and len(checks) + len(implicit) == 1:
                if term[0] == "lt" and term[2][1] in wide:
                    return "zero", ("shr", ("lit", term[2][1].bit_length()-1), a)
                if term[0] == "le" and term[2][1] + 1 in wide:
                    return "zero", ("shr", ("bits", term[2][1].bit_length()), a)
            if packed or (b[0] == "lit" and b[1] in wide):
                if term[0] == "mod" and power(b):
                    return "mask", literal(b[1]-1), a
                if term[0] == "div" and power(b):
                    return "shr", literal(b[1].bit_length()-1), a
            if packed and term[0] == "mul" and power(a):
                return "shl", literal(a[1].bit_length()-1), b
            if term[0] == "sub":
                return remainder(a, b) or ("sub", a, b)
            return term[0], a, b
        return term

    tests = tuple((condition(physical(x)), x in implicit) for x in checks + implicit)
    # CALLER is supported for event fields. The generic path handles other
    # uses (including guards with typed addresses) and large payloads.
    if any(("sender", None) in nodes(x) for x in (*checks, *implicit, *writes.values(), *answers)):
        return None
    typed = {i: reasons[x] for i, x in enumerate(checks) if reasons and reasons.get(x)}
    known = (*facts, *checks)
    seq = search(tuple(slots.items()), tests,
                 tuple((k, physical(fold(v, known))) for k, v in writes.items()),
                 tuple(physical(fold(v, known)) for v in (*fields, *answers)),
                 frozenset(typed), tuple(map(physical, entry)))
    if seq is None:
        return None
    code = bytearray()
    for op in seq:
        if isinstance(op, bytes):
            code.extend(op)
        else:
            i, live = op
            _, debit = tests[i]
            if debit and debit_heads is not None:
                debit_heads.add(static_head(slots, live))
            if i in typed:
                # Error encoders see the stack at the taken JUMPI. Use the
                # same relocation mechanism as the simple scheduler.
                # An old packed word is not its low logical field.
                material = [("word", x[1]) if x[0] == "scalar" and derived and x[1] in derived
                            else x for x in live]
                edges.append((len(code)+1, material, typed[i]))
                code.extend(push(256))
            else:
                code.extend(push(denied if debit else reject))
            code.append(0x57)
    return bytes(code)


def capacity_plan(slots, check, writes, answers, reject, bounds, wide):
    """Fuse n < radix - x (or n <= radix - 1 - x) with x += n.

    Both the argument and wrapped sum must have zero high bits. If the old
    scalar also fits, two narrow inputs cannot overflow the 256-bit word.
    Keep the computed sum and argument live for the ordinary suffix search.
    """
    op, n, rhs = check
    if op not in ("le", "lt") or n[0] != "arg" or rhs[0] != "sub" or rhs[1][0] != "lit":
        return None
    _, limit, base = rhs
    radix = limit[1] + (op == "le")
    if not (2**48 <= radix < 2**256 and radix.bit_count() == 1):
        return None
    if base[0] != "scalar" or bounds.get(base, 2**256) >= radix:
        return None
    value = writes.get(base[1])
    if value not in (("add", base, n), ("add", n, base)):
        return None
    suffix = plan(slots, [], [], writes, answers, reject, reject, None,
                  entry=(value, n), wide=wide)
    if suffix is None:
        return None
    return (leaf(n, slots)[0] + leaf(base, slots)[0]
            + bytes([0x81, 1, 0x80, 0x82, 0x17]) + push(radix.bit_length() - 1)
            + b"\x1c" + push(reject) + b"\x57" + suffix)
