"""Short nonpayable dispatcher checked by FormalEVM.IR.Auto.Compact.

Handlers inherit [selector] except the fused last arm, whose stack is empty.
All offsets are indexed by source position, even after reordering.
"""


def make(tags, arities, emit, *, denied=False, order=None, fused=False, masked=False,
         local=False, grouped=False, relocations=None):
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
            # A shared minimum plus CALLVALUE produce a single flag. The
            # invalid selector zero must miss, including the terminal XOR.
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
    prefix = 13 if common else 7 if local else 9 - int(masked)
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
    elif common:
        head = bytearray.fromhex("5f3560e01c60")
        head.extend((common, 0x36, 0x10, 0x34, 0x17, 0x15, 0x02))
    elif masked:
        # CALLVALUE ISZERO MUL maps all payable requests to the absent tag 0.
        head = bytearray.fromhex("5f3560e01c341502")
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
