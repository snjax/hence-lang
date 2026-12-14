"""Untrusted search over certified Inventory templates, scored on one Cancun history.

The estimator handles only these short, acyclic bodies. It supplies no hypotheses
to Lean and the chosen image goes through the ordinary package verifier.
"""
from collections import Counter
from itertools import permutations, product
import re


def uint(n):
    if type(n) is not int or not 0 <= n < 2**256:
        raise ValueError("Expected uint256")
    return n


def transactions(parsed, profile):
    methods = {m["name"]: m for m in parsed["methods"]}
    if set(profile) != {"calls"} or not isinstance(profile["calls"], list):
        raise ValueError("Expected a calls array")
    for row in profile["calls"]:
        if not isinstance(row, dict):
            raise ValueError("Expected a transaction object")
        value = uint(row.get("value", 0))
        if "data" in row and not set(row) - {"data", "value"}:
            if not isinstance(row["data"], str) or not re.fullmatch("0x(?:[0-9a-fA-F]{2})*", row["data"]):
                raise ValueError("Expected byte-aligned hexadecimal calldata")
            data = bytes.fromhex(row["data"][2:])
        elif isinstance(row.get("method"), str) and row["method"] in methods:
            m = methods[row["method"]]
            extra = set(row) - {"method", "value"}
            if extra != ({"amount"} if m["op"] == "move" else set()):
                raise ValueError("Specify amount exactly for move methods")
            data = m["selector"].to_bytes(4, "big")
            if extra:
                data += uint(row["amount"]).to_bytes(32, "big")
        else:
            raise ValueError("Expected a known method or raw data")
        yield data, value


def calldata(data):
    return 16 * len(data) - 12 * data.count(0)


def creation(plan, init, rt):
    words = (len(rt) + 31) // 32
    writes = sum(22100 + 3 + (3 if plan["layout"][x] else 2)
                 for x, n in plan["initial"] if n and x in plan["layout"])
    return (53000 + calldata(init) + 2 * ((len(init) + 31) // 32) + 19 + writes +
            16 + 6 * words + words * words // 512 + 200 * len(rt))


def charge(code, data, value, storage):
    """One fresh transaction. Inventory loads each written slot and writes it at most once."""
    stack, warm, changes = [], set(), {}
    gas, pc, refund = 21000 + calldata(data), 0, 0
    for _ in range(len(code)):
        op = code[pc]
        pc += 1
        if op in (0, 0xf3, 0xfd):
            if op == 0xfd:
                return gas
            storage.update(changes)
            return gas - min(gas // 5, refund)
        if 0x5f <= op <= 0x7f:
            n = op - 0x5f
            stack.append(int.from_bytes(code[pc:pc+n], "big"))
            pc += n
            gas += 3 if n else 2
        elif op in (0x80, 0x81, 0x90):
            if op == 0x90:
                stack[-2], stack[-1] = stack[-1], stack[-2]
            else:
                stack.append(stack[0x7f-op])
            gas += 3
        elif op in (0x01, 0x03, 0x10, 0x14, 0x17, 0x18, 0x1c):
            a, b = stack.pop(), stack.pop()
            if op == 0x01:
                result = a + b
            elif op == 0x03:
                result = a - b
            elif op == 0x10:
                result = int(a < b)
            elif op == 0x14:
                result = int(a == b)
            elif op == 0x17:
                result = a | b
            elif op == 0x18:
                result = a ^ b
            else:
                result = b >> a
            stack.append(uint(result))
            gas += 3
        elif op in (0x34, 0x36):
            stack.append(value if op == 0x34 else len(data))
            gas += 2
        elif op == 0x35:
            start = stack.pop()
            stack.append(int.from_bytes(data[start:start+32].ljust(32, b"\0"), "big"))
            gas += 3
        elif op == 0x57:
            dst = stack.pop()
            if stack.pop():
                pc = dst
            gas += 10
        elif op == 0x5b:
            gas += 1
        elif op == 0x52:
            # A single MSTORE at offset zero, including memory expansion.
            if stack.pop():
                raise ValueError("Unexpected memory offset")
            stack.pop()
            gas += 6
        elif op == 0x54:
            key = stack.pop()
            stack.append(changes.get(key, storage[key]))
            gas += 100 if key in warm else 2100
            warm.add(key)
        elif op == 0x55:
            key, n = stack.pop(), stack.pop()
            if key in changes or key not in warm:
                raise ValueError("Unexpected storage access")
            old = storage[key]
            changes[key] = n
            gas += 100 if old == n else 2900 if old else 20000
            if old and not n:
                refund += 4800
        else:
            raise ValueError(f"Unsupported Inventory opcode {op}")
    raise ValueError("Unexpected control flow")


def estimate(proposal, calls):
    plan, init, rt = proposal
    initial = dict(plan["initial"])
    storage = {i: initial.get(x, 0) for x, i in plan["layout"].items()}
    return [creation(plan, init, rt)] + [charge(rt, data, value, storage) for data, value in calls]


def orders(parsed, calls, exhaustive):
    rows = parsed["methods"]
    names = [m["name"] for m in rows]
    moves = [m["name"] for m in rows if m["op"] == "move"]
    reads = [m["name"] for m in rows if m["op"] == "read"]
    if exhaustive:
        return list(permutations(names)), [ms + rs for ms, rs in product(permutations(moves), permutations(reads))]
    # Cap factorial growth. Try the declaration order and the most frequently
    # reached tags first. Sized skips paid requests and short move requests.
    by_tag = {m["selector"].to_bytes(4, "big"): m for m in rows}
    ordinary = Counter()
    sized = Counter()
    for data, value in calls:
        m = by_tag.get(data[:4].ljust(4, b"\0"))
        if m:
            ordinary[m["name"]] += 1
            if not value and (len(data) >= 36 or m["op"] == "read"):
                sized[m["name"]] += 1
    standard = [tuple(names), tuple(sorted(names, key=lambda k: -ordinary[k]))]
    short = [tuple(moves + reads)]
    ms = sorted(moves, key=lambda k: -sized[k])
    rs = sorted(reads, key=lambda k: -sized[k])
    # A different final view can move a jump destination into range.
    for last in rs:
        short.append(tuple(ms + [x for x in rs if x != last] + [last]))
    return list(dict.fromkeys(standard)), list(dict.fromkeys(short))


def choices(parsed, calls, exhaustive):
    slots = parsed["slots"]
    standard, short = orders(parsed, calls, exhaustive)
    if len(slots) > 257:
        raise ValueError("At most 256 stored fields and one derived field")
    if len(slots) > 5:
        hot = Counter()
        methods = {m["selector"].to_bytes(4, "big"): m for m in parsed["methods"]}
        for data, value in calls:
            m = methods.get(data[:4])
            if not value and m:
                hot[m["src"]] += 1
                if "dst" in m:
                    hot[m["dst"]] += 1

    def zero_keys(fields):
        if len(slots) <= 5:
            return fields or [None]
        # Large schemes try declaration order and the busiest stored field.
        return list(dict.fromkeys((fields[0], max(fields, key=lambda k: hot[k]))))

    for first in zero_keys(slots):
        for order in standard:
            yield dict(router="standard", order=list(order), first=first)
    if len(parsed["methods"]) > 23:  # short table alone would exceed the PUSH1 limit
        return
    for hidden in [None, *slots]:
        for first in zero_keys([x for x in slots if x != hidden]):
            for order in short:
                args = dict(router="sized", order=list(order), first=first)
                if hidden is not None and len(slots) == 2:
                    # Both templates emit the same body when exactly one slot remains.
                    args["kept"] = first
                else:
                    args["derived"] = hidden
                yield args
    if len(slots) == len(parsed["methods"]) == 1:
        yield dict(router="constant")


def choose(parsed, profile, assemble):
    calls = list(transactions(parsed, profile))
    exhaustive = len(parsed["slots"]) <= 5 and len(parsed["methods"]) <= 6 and len(calls) <= 100
    best = None
    scored = 0
    for args in choices(parsed, calls, exhaustive):
        try:
            proposal = assemble(parsed, **args)
        except ValueError:  # e.g. selector suffix or jump target does not admit PUSH1
            continue
        gas = estimate(proposal, calls)
        scored += 1
        rank = (sum(gas), gas[0], len(proposal[2]))
        if best is None or rank < best:
            best = rank
            winner = proposal
    if best is None:
        raise ValueError("No Inventory layout fits")
    plan = winner[0]
    return winner, dict(candidates=scored, orderSearch="all" if exhaustive else "frequency",
                        calls=len(calls), estimatedGas=best[0], deployment=best[1], runtimeBytes=best[2],
                        **{k: plan[k] for k in ("router", "order", "layout", "kept", "derived") if k in plan})
