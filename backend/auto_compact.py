"""Short nonpayable dispatcher checked by FormalEVM.IR.Auto.Compact.

Handlers inherit [selector] except the fused last arm. The optional shared
operand(s) are below this selector, also available in the last arm.
All offsets are indexed by source position, even after reordering.
"""


def _straight(code):
    pc = 0
    while pc < len(code):
        op = code[pc]
        # Moving instructions would invalidate branch and relocation offsets.
        if op in (0x56, 0x57, 0x58, 0x5b):
            return False
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    return pc == len(code)


def _hoist(order, arity, emit):
    """Cache a common CALLDATALOAD below the selector on all paths.

    The terminal arm can also have a PUSH1 before its load. Move that
    literal with the load so this arm never needs a stack repair.
    """
    last = order[-1]
    bodies = {k: emit(k, 1, 1) for k in order}
    end = bodies[last]
    if len(end) < 3 or end[0] != 0x60:
        return b"", emit
    width = 5 if end[2] == 0x60 else 3
    prefix = end[:width]
    if (len(prefix) != width or prefix[-3] != 0x60 or prefix[-1] != 0x35
            or prefix[-2] not in range(4, 4+32*arity, 32)
            or any(not bodies[k].startswith(prefix[-3:]) for k in order[:-1])
            or not all(map(_straight, bodies.values()))):
        return b"", emit

    def shared(k, _denied, _reject):
        # The selector is dead after the taken comparison. POP exposes
        # the common operand in two gas instead of copying it with DUP2.
        # The suffix is compiled for a fresh stack under that operand.
        return bodies[k][width:] if k == last else b"\x50" + bodies[k][3:]

    return prefix, shared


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
         local=False, grouped=False, relocations=None, preload=False, precheck=False):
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
        if (32 if common else 26) + 22*n + 21*shared + 1 > 235:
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
        cache, emit = _hoist(order, arities[0], emit)
    mask = _mask(tags) if masked else b""
    if precheck:
        if not cache:
            raise ValueError("precheck needs a shared ABI operand")
        # Nine bytes guard length and CALLVALUE, then read the argument
        # and selector only after an accepted request.
        prefix = 9 + len(cache) + 5
    elif common:
        prefix = 11 + len(cache) + len(mask)
    elif masked:
        prefix = 6 + len(mask)
    else:
        prefix = 7 if local else 9
    head_size = prefix + 10*n - int(fused) + 5*int(fold_size) + 7*shared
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
    elif masked:
        head = bytearray.fromhex("5f3560e01c34")
        head.extend(mask)
    else:
        head = bytearray((0x34, 0x60, reject, 0x57))
        head.extend(bytes.fromhex("5f3560e01c"))
    floor = common
    for k in order:
        if grouped and thresholds[k] > floor:
            floor = thresholds[k]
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
