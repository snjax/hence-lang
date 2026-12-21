"""Z3 checks for linked storage fragments and their representation invariant.

This is an experimental checker, separate from package verification. ABI decoding,
the stack on entry and a non-static frame are premises of each fragment.
"""

from dataclasses import dataclass

import z3 as z
from layout import CAPACITY, COUNTER, U

from backend import generate, lift_emit


def word(n):
    return z.BitVecVal(n, 256)


def address(name):
    return z.ZeroExt(96, z.BitVec(name, 160))


def integer(x):
    x = z.simplify(x)
    if not z.is_bv_value(x):
        raise ValueError("expected a concrete PC or calldata offset")
    return x.as_long()


@dataclass(frozen=True)
class Exit:
    path: z.BoolRef
    ok: bool
    storage: z.ArrayRef
    stack: tuple


BINARY = {
    0x01: lambda a, b: a + b,
    0x03: lambda a, b: a - b,
    0x10: lambda a, b: z.If(z.ULT(a, b), word(1), word(0)),
    0x17: lambda a, b: a | b,
    0x1B: lambda a, b: b << a,
    0x1C: lambda a, b: z.LShR(b, a),
}


def execute(code, start, end, reject, state, caller, calldata):
    """Explore all arms. A jump outside [start, end] must land on an empty revert."""
    dests = set(generate.jumpdests(code))
    if (
        reject not in dests
        or code[reject : reject + 4] != bytes.fromhex("5b5f5ffd")
        or not 0 <= start < end
        or end not in dests
        or start <= reject <= end
    ):
        raise ValueError("invalid fragment boundary")
    todo = [(start, z.BoolVal(True), state, [])]
    while todo:
        pc, path, memory, stack = todo.pop()
        while pc != end:
            if pc == reject:
                yield Exit(path, False, state, ())
                break
            if not start <= pc < end:
                raise ValueError("out of bounds")
            op = code[pc]
            pc += 1
            if 0x5F <= op <= 0x7F:
                width = op - 0x5F
                stack.append(word(int.from_bytes(code[pc : pc + width], "big")))
                pc += width
            elif 0x80 <= op <= 0x9F:
                lift_emit.shuffle(stack, op, pc - 1)
            elif op == 0x33:
                stack.append(caller)
            elif op == 0x35:
                stack.append(calldata[integer(stack.pop())])
            elif op == 0x50:
                stack.pop()
            elif op == 0x54:
                stack.append(memory[stack.pop()])
            elif op == 0x55:
                memory = z.Store(memory, stack.pop(), stack.pop())
            elif op in (0x56, 0x57):
                dest = integer(stack.pop())
                if dest not in dests or (dest != reject and not pc <= dest <= end):
                    raise ValueError("unexpected jump target")
                if op == 0x56:
                    pc = dest
                else:
                    test = stack.pop()
                    todo.append((dest, z.And(path, test != 0), memory, stack.copy()))
                    path = z.And(path, test == 0)
            elif op == 0x15:
                stack.append(z.If(stack.pop() == 0, word(1), word(0)))
            elif op == 0x5B:
                continue
            elif op in BINARY:
                stack.append(z.simplify(BINARY[op](stack.pop(), stack.pop())))
            else:
                raise ValueError(f"unsupported opcode {op:#x}")
            if len(stack) > 1024:
                raise ValueError("stack overflow")
        else:
            yield Exit(path, True, memory, tuple(stack))


class Counterexample(ValueError):
    pass


def prove(name, assumptions, goal):
    solver = z.SolverFor("QF_AUFBV")
    solver.set(timeout=30000)
    solver.add(z.simplify(z.And(*assumptions, z.Not(goal)), blast_select_store=True))
    answer = solver.check()
    if answer == z.unknown:
        raise RuntimeError(f"{name}: {solver.reason_unknown()}")
    if answer == z.sat:
        raise Counterexample(f"{name}: {solver.model()}")


def valid(base, count):
    high = z.LShR(base, 160)
    return z.Or(base == 0, z.And((base & (U - 1)) == 0, z.UGE(high, 4), z.ULE(high, count + 3)))


def lookup(state, major, minor):
    base = state[2 * U + major]
    return z.If(base == 0, word(0), state[base + minor])


STATE = z.Array("storage", z.BitVecSort(256), z.BitVecSort(256))
OWNER, SPENDER = address("owner"), address("spender")
AMOUNT = z.BitVec("amount", 256)


def replay(code, labels, axis, name, kind):
    amount = AMOUNT
    major, minor = (OWNER, SPENDER) if axis == "owner" else (SPENDER, OWNER)
    # Every valid index is a 96-bit row number in the high bits.
    # Store that number at this one key in an otherwise arbitrary array.
    base = z.Concat(z.BitVec("base", 96), z.BitVecVal(0, 160))
    state = z.Store(STATE, 2 * U + major, base)
    count = state[COUNTER]
    context = [z.ULE(count, CAPACITY), valid(base, count)]
    current = lookup(state, major, minor)
    if kind == "read":
        caller, args = address("caller"), {4: OWNER, 36: SPENDER}
        ok, expected, result = z.BoolVal(True), state, (current,)
    elif kind == "set":
        caller, args = OWNER, {4: SPENDER, 36: amount}
        create = z.And(base == 0, amount != 0)
        ok = z.Implies(create, z.ULT(count, CAPACITY))
        new = (count + 4) << 160
        allocated = z.Store(z.Store(state, COUNTER, count + 1), 2 * U + major, new)
        expected = z.If(
            create,
            z.Store(allocated, new + minor, amount),
            z.If(base == 0, state, z.Store(state, base + minor, amount)),
        )
        result = ()
    elif kind in ("sub", "subFinite"):
        caller, args = SPENDER, {4: OWNER, 36: address("recipient"), 68: amount}
        ok = z.ULE(amount, current)
        unchanged = z.Or(base == 0, z.And(kind == "subFinite", current == word(-1)))
        expected = z.If(unchanged, state, z.Store(state, base + minor, current - amount))
        result = (amount,)
    else:
        raise ValueError("unknown table operation")
    paths = list(
        execute(code, labels[name + ".start"], labels[name + ".end"], labels["reject"], state, caller, args)
    )
    prove(name + " coverage", context, z.Or([leaf.path for leaf in paths]))
    for i, leaf in enumerate(paths):
        goal = z.Not(ok)
        if leaf.ok:
            if len(leaf.stack) != len(result):
                raise ValueError("wrong stack height")
            probe = z.BitVec("probe", 256)
            goal = z.And(
                ok, leaf.storage[probe] == expected[probe], *(a == b for a, b in zip(leaf.stack, result))
            )
        prove(f"{name} path {i}", context + [leaf.path], goal)
    return len(paths)


def verify_fragments(proposal, code, labels, axis):
    if axis not in ("owner", "spender"):
        raise ValueError("unsupported axis")
    _, reads, writes, *_ = proposal
    kinds = {name: "read" for name in reads.pairs}
    for name, row in writes.rows.items():
        if "pairBase" in row:
            kinds[name] = row["tests"][0][0] if row["tests"] else "set"
    return {name: replay(code, labels, axis, name, kind) for name, kind in kinds.items()}


def verify_layout():
    """Quantifier-free induction steps, instantiated at arbitrary addresses and slots.

    A table has valid unique allocated rows, and every cell above the frontier
    is zero. A new row changes just one index. Existing entries never resize.
    """
    x, y, other, col = map(address, ("x", "y", "other", "col"))
    key, value = z.BitVecs("key value", 256)
    count = z.ZeroExt(160, z.BitVec("count", 96))
    old = z.Concat(z.BitVec("old", 96), z.BitVecVal(0, 160))
    state = z.Store(z.Store(STATE, COUNTER, count), 2 * U + x, old)
    foreign = state[2 * U + other]
    assumptions = [
        z.ULE(count, CAPACITY),
        valid(old, count),
        valid(foreign, count),
        z.Implies(z.And(x != other, old != 0), old != foreign),
    ]

    def fresh(k, n):
        return z.UGT(z.LShR(k, 160), n + 3)

    # The constructor starts with an empty table. Any writes in scalar
    # and balance banks preserve the directory and the complete table.
    empty = z.K(z.BitVecSort(256), word(0))
    prove("empty", [], z.And(empty[COUNTER] == 0, empty[2 * U + x] == 0, empty[key] == 0))
    slot = z.BitVec("balanceSlot", 256)
    prove("low bank", [z.ULT(slot, 2 * U), z.UGE(key, 2 * U)], z.Store(STATE, slot, value)[key] == STATE[key])

    # An absent zero assignment or a zero debit is the identity. The only
    # nontrivial cases are assignment to an existing key and row creation.
    for create in (False, True):
        new_count = count + 1 if create else count
        base = (count + 4) << 160 if create else old
        pre = assumptions + ([old == 0, z.ULT(count, CAPACITY)] if create else [old != 0])
        allocated = z.Store(z.Store(state, COUNTER, new_count), 2 * U + x, base) if create else state
        post = z.Store(allocated, base + y, value)
        index = post[2 * U + other]
        prove(
            "directory",
            pre,
            z.And(
                post[COUNTER] == new_count,
                z.ULE(new_count, CAPACITY),
                post[2 * U + x] == base,
                base != 0,
                valid(base, new_count),
                z.Implies(x != other, z.And(index == foreign, index != base)),
                valid(index, new_count),
            ),
        )
        prove("reserved slots", pre + [z.ULT(key, 2 * U)], post[key] == state[key])
        prove(
            "freshness",
            pre + [fresh(key, new_count), z.Implies(fresh(key, count), state[key] == 0)],
            post[key] == 0,
        )
        prove("write", pre, lookup(post, x, y) == value)
        unaffected = pre + [z.Or(x != other, y != col)]
        same = lookup(post, other, col) == lookup(state, other, col)
        if create:
            # A single arbitrary column in the next row suffices. Ensure
            # omitting the zero-initialization hypothesis gives a witness.
            try:
                prove("missing initialization", unaffected, same)
            except Counterexample:
                pass
            else:
                raise ValueError("missing freshness test was vacuous")
            unaffected.append(z.Implies(fresh(base + col, count), state[base + col] == 0))
        prove("other pairs", unaffected, same)
