"""Short nonpayable dispatcher checked by FormalEVM.IR.Auto.Compact.

The handler inherits [selector] at the bottom of the stack. All offsets
are indexed by source position, even when the jump order is changed.
"""


def make(tags, arities, emit, *, denied=False, order=None):
    """emit(index, denied, reject) yields a terminating handler as bytes.

    JUMP targets use one byte. Raise ValueError to let the caller choose
    another dispatcher when a tag needs a full size test or an offset is
    too large. The denied arm is shared with the rollback landing pad.
    """
    n = len(tags)
    if (not 1 <= n <= 8 or len(arities) != n or len(set(tags)) != n
            or any(type(t) is not int or not 0 < t < 2**32 or t % 256 == 0 for t in tags)):
        raise ValueError("expected one to eight distinct selectors ending in a nonzero byte")
    if any(type(k) is not int or not 0 <= k <= 7 for k in arities):
        raise ValueError("compact arity must be between zero and seven")
    keys = list(range(n))
    order = keys if order is None else list(order)
    if sorted(order) != keys:
        raise ValueError("expected one branch per method")
    entries, starts = [0]*n, [0]*n
    last = order[-1]
    head_size = 9 + 10*n
    immediate = emit(last, 1, 1)
    tail = head_size + (7 if arities[last] else 0) + len(immediate)
    reject = tail + (4 if denied else 0)
    if reject > 255:
        raise ValueError("compact rejection offset exceeds one byte")
    rt = bytearray(head_size)

    def handler(k):
        entries[k] = len(rt)
        if arities[k]:
            rt.extend((0x60, 4 + 32*arities[k], 0x36, 0x10, 0x60, reject, 0x57))
        starts[k] = len(rt)
        rt.extend(emit(k, tail, reject))

    handler(last)
    if len(rt) != tail:
        raise ValueError("compact handler depends on immediate width")
    if denied:
        rt.extend(bytes.fromhex("5b5f5f55"))
    rt.extend(bytes.fromhex("5b5f5ffd"))
    for k in order[:-1]:
        if len(rt) > 255:
            raise ValueError("compact entry offset exceeds one byte")
        rt.append(0x5b)
        handler(k)

    head = bytearray((0x34, 0x60, reject, 0x57))
    head.extend(bytes.fromhex("5f3560e01c"))
    for k in order:
        head.extend((0x80, 0x63))
        head.extend(tags[k].to_bytes(4, "big"))
        if k == last:
            head.extend((0x18, 0x60, reject, 0x57))
        else:
            head.extend((0x14, 0x60, entries[k]-1, 0x57))
    assert len(head) == head_size
    rt[:head_size] = head
    return bytes(rt), entries, starts
