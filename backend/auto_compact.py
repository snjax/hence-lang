"""Short nonpayable dispatcher checked by FormalEVM.IR.Auto.Compact.

Handlers inherit [selector] except the fused last arm. The optional shared
operand(s) are below this selector, also available in the last arm.
All offsets are indexed by source position, even after reordering.
"""
from itertools import permutations

from backend.auto_guards import path_charge


def _straight(code):
    pc = 0
    while pc < len(code):
        op = code[pc]
        # Moving instructions would invalidate branch and relocation offsets.
        if op in (0x56, 0x57, 0x58, 0x5b):
            return False
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    return pc == len(code)


def _word_fee(code):
    """Exact variable part of a scalar return. Ignore the common memory tail."""
    if not code.endswith(bytes.fromhex("5f52595ff3")):
        return None
    code = code[:-5]
    pc = 0
    while pc < len(code):
        op = code[pc]
        # Keep storage, logs and other state-dependent charges out of the model.
        if not (0x5f <= op <= 0x9f or op in (1, 2, 3, 4, 6, 0x33, 0x35) or 0x10 <= op <= 0x1c):
            return None
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    return path_charge(code) if pc == len(code) else None


def _balance(tags, order, prefix, bodies):
    """Minimize the worst hit for equal weights without increasing the sum.

    All proposals have identical size and zero-byte counts. Exclude aliases
    (sharing depends on the terminal), and keep all destinations in PUSH1.
    """
    n = len(order)
    if (len(set(bodies.values())) != n
            or 14 + len(prefix) + 10*n + sum(map(len, bodies.values())) + n + 4 > 255):
        return order
    fees = {}
    for k in order:
        fee = _word_fee(bodies[k])
        if fee is None:
            return order
        # Inputs have the same shape. For identical argument words the
        # only varying intrinsic charge is the selector (4/16 gas per byte).
        fees[k] = fee - 12 * tags[k].to_bytes(4, "big").count(0)

    # An ordinary branch pays 22 for each comparison and one for JUMPDEST.
    # The terminal XOR costs 19 and consumes the selector. If its literal
    # moves into a taken arm, use PUSH1 DUP3 to reach below the selector
    # instead of POP. That literal then costs nothing on all other paths.
    literal = order[-1] if len(prefix) == 5 else None

    def cost(seq):
        shared = 3 if seq[-1] == literal else 0
        hits = [shared + 22*(i+1) + 1 + fees[k] + (3 if k == literal else 2)
                for i, k in enumerate(seq[:-1])]
        hits.append(22*(n-1) + 19 + fees[seq[-1]])
        return max(hits), sum(hits)

    before = best = cost(order)
    result = order
    # Bounded to eight selectors. Ascending tags break ties between
    # improvements independently of their declaration order.
    for seq in permutations(sorted(order, key=tags.__getitem__)):
        if tags[seq[-1]] % 256:
            score = cost(seq)
            if score[1] <= before[1] and score < best:
                result, best = list(seq), score
    return result


def _hoist(order, arity, emit, rank_tags):
    """Cache a common CALLDATALOAD below the selector on all paths.

    The terminal arm can also have a PUSH1 before its load. Move that
    literal with the load so this arm never needs a stack repair.
    """
    last = order[-1]
    bodies = {k: emit(k, 1, 1) for k in order}
    end = bodies[last]
    if len(end) < 3 or end[0] != 0x60:
        return b"", emit, order
    width = 5 if end[2] == 0x60 else 3
    prefix = end[:width]
    if (len(prefix) != width or prefix[-3] != 0x60 or prefix[-1] != 0x35
            or prefix[-2] not in range(4, 4+32*arity, 32)
            or any(not bodies[k].startswith(prefix[-3:]) for k in order[:-1])
            or not all(map(_straight, bodies.values()))):
        return b"", emit, order

    literal = last if width == 5 else None
    if rank_tags is not None:
        order = _balance(rank_tags, order, prefix, bodies)
        last = order[-1]
        if literal != last:
            prefix, width = prefix[-3:], 3

    def shared(k, _denied, _reject):
        if k == literal and k != last:
            return bodies[k][:2] + b"\x82" + bodies[k][5:]
        # The selector is dead after the taken comparison. POP exposes
        # the common operand in two gas instead of copying it with DUP2.
        # The suffix is compiled for a fresh stack under that operand.
        return bodies[k][width:] if k == last else b"\x50" + bodies[k][3:]

    return prefix, shared, order


def _mask(tags):
    # SHL by a nonzero rejection word always gives an even word, including
    # shifts past the top of the EVM word. SHR of a 32-bit selector by a
    # nonzero word always clears bit 31. Either operation costs 3 gas.
    if all(t & 1 for t in tags):
        return b"\x1b"
    if all(t >= 1 << 31 for t in tags):
        return b"\x1c"
    # Otherwise reserve the absent tag zero with ISZERO MUL.
    return b"\x15\x02"


def make(tags, arities, emit, *, denied=False, order=None, fused=False, masked=False,
         local=False, grouped=False, relocations=None, preload=False, precheck=False,
         balance=False, filter_sizes=False, filter_value=False):
    """emit(index, denied, reject) yields a terminating handler as bytes.

    JUMP targets use one byte. Raise ValueError to let the caller choose
    another dispatcher when a tag needs a full size test or an offset is
    too large. The denied arm is shared with the rollback landing pad.
    """
    n = len(tags)
    if (not 1 <= n <= 8 or len(arities) != n or len(set(tags)) != n
            or any(type(t) is not int or not 0 <= t < 2**32 for t in tags)):
        raise ValueError("expected one to eight distinct selectors")
    if not grouped and any(t % 256 == 0 for t in tags):
        raise ValueError("expected one to eight distinct selectors ending in a nonzero byte")
    if any(type(k) is not int or not 0 <= k <= 7 for k in arities):
        raise ValueError("compact arity must be between zero and seven")
    keys = list(range(n))
    order = keys if order is None else list(order)
    if sorted(order) != keys:
        raise ValueError("expected one branch per method")
    shared = 0
    common = 0
    if filter_value and not filter_sizes:
        raise ValueError("a value filter needs size filters")
    if filter_sizes and (not grouped or masked or not all(tags)):
        raise ValueError("size filters require grouped dispatch with nonzero selectors")
    if grouped:
        if not fused or local:
            raise ValueError("grouped dispatch requires a fused terminal")
        # All shorter arms have been ruled out at the next length test.
        # Preserve hotness order among methods requiring the same length.
        # If the tag ends in 00, short calldata can match via zero padding.
        # A zero-argument method with such a tag needs a four-byte gate.
        thresholds = [4 + 32*a if a or t % 256 == 0 else 0 for a, t in zip(arities, tags)]
        order.sort(key=thresholds.__getitem__)
        if masked:
            # A shared minimum plus CALLVALUE produce a single flag.
            # Every invalid selector must miss, including the terminal XOR.
            if not all(tags) or not arities[0] or len(set(arities)) != 1 or not tags[order[-1]] % 256:
                raise ValueError("masked group requires equal positive arities, nonzero tags and unpadded terminal")
            common = thresholds[0]
        shared = len(set(thresholds)-{0, common})
        if (21 if filter_value else 32 if common else 26) + 22*n + (13 if filter_sizes else 21)*shared + 1 > 235:
            raise ValueError("grouped dispatch exceeds the certified entry gas bound")
    entries, starts = [0]*n, [0]*n
    last = order[-1]
    # A local CALLVALUE check shares each arm's existing rejection branch.
    # Nonterminal zero-argument arms have no such branch.
    if local and (not fused or masked or any(not arities[k] for k in order[:-1])):
        raise ValueError("local nonpayable checks require a length gate or a fused terminal")
    # Fused last arm consumes the selector instead of duplicating it.
    # XOR and the optional length predicate share the same conditional jump.
    fold_size = fused and not grouped and arities[last] != 0
    cache = b""
    if common and preload and n > 1:
        cache, emit, order = _hoist(order, arities[0], emit, tags if balance else None)
        last = order[-1]
    # The size filters reserve zero as a permanent miss. Multiplication
    # by ISZERO(CALLVALUE) can safely use the same sentinel on every path.
    mask = b"\x15\x02" if filter_value else _mask(tags) if masked else b""
    if precheck:
        if not cache:
            raise ValueError("precheck needs a shared ABI operand")
        # Nine bytes guard length and CALLVALUE, then read the argument
        # and selector only after an accepted request.
        prefix = 9 + len(cache) + 5
    elif common:
        prefix = 11 + len(cache) + len(mask)
    elif masked or filter_value:
        prefix = 6 + len(mask)
    else:
        prefix = 7 if local else 9
    head_size = prefix + 10*n - int(fused) + 5*int(fold_size) + (5 if filter_sizes else 7)*shared
    immediate = emit(last, 1, 1)
    tail = head_size + (7 if arities[last] and not fused else 0) + len(immediate)
    if type(denied) is bool:
        denied = bytes.fromhex("5b5f5fa0") if denied else b""
    reject = tail + len(denied)
    if reject > 255:
        raise ValueError("compact rejection offset exceeds one byte")
    rt = bytearray(head_size)

    def handler(k):
        entries[k] = len(rt)
        if not grouped and arities[k] and not (fused and k == last):
            rt.extend((0x60, 4 + 32*arities[k], 0x36, 0x10))
            if local:
                rt.extend((0x34, 0x17))
            rt.extend((0x60, reject, 0x57))
        starts[k] = len(rt)
        rt.extend(emit(k, tail, reject))

    handler(last)
    if len(rt) != tail:
        raise ValueError("compact handler depends on immediate width")
    rt.extend(denied)
    rt.extend(bytes.fromhex("5b5f5ffd"))
    seen = {}
    for k in order[:-1]:
        offset = len(rt)
        rt.append(0x5b)
        handler(k)
        if relocations is not None:
            # Include the whole arity gate and the still unresolved
            # jumps. Equal placeholders need not denote equal errors.
            key = (bytes(rt[offset:]), relocations(k))
            if key in seen:
                del rt[offset:]
                entries[k], starts[k] = seen[key]
                continue
            seen[key] = entries[k], starts[k]
        if offset > 255:
            raise ValueError("compact entry offset exceeds one byte")

    if local:
        head = bytearray.fromhex("5f3560e01c")
    elif precheck:
        head = bytearray((0x60, common, 0x36, 0x10, 0x34, 0x17, 0x60, reject, 0x57))
        head.extend(cache)
        head.extend(bytes.fromhex("5f3560e01c"))
    elif common:
        head = bytearray(cache) + bytes.fromhex("5f3560e01c60")
        head.extend((common, 0x36, 0x10, 0x34, 0x17))
        head.extend(mask)
    elif masked or filter_value:
        head = bytearray.fromhex("5f3560e01c34")
        head.extend(mask)
    else:
        head = bytearray((0x34, 0x60, reject, 0x57))
        head.extend(bytes.fromhex("5f3560e01c"))
    floor = common
    for k in order:
        if grouped and thresholds[k] > floor:
            floor = thresholds[k]
            if filter_sizes:
                # Monotone groups let one failed size check zero the selector
                # for this and every later comparison, including terminal XOR.
                head.extend((0x60, floor-1, 0x36, 0x11, 0x02))
            else:
                head.extend((0x60, floor, 0x36, 0x10, 0x60, reject, 0x57))
        if not (fused and k == last):
            head.append(0x80)
        head.append(0x63)
        head.extend(tags[k].to_bytes(4, "big"))
        if k == last:
            head.append(0x18)
            if fold_size:
                head.extend((0x60, 4 + 32*arities[k], 0x36, 0x10, 0x17))
            if local:
                head.extend((0x34, 0x17))
            head.extend((0x60, reject, 0x57))
        else:
            head.extend((0x14, 0x60, entries[k]-1, 0x57))
    assert len(head) == head_size
    rt[:head_size] = head
    return bytes(rt), entries, starts
