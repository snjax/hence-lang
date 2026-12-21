"""Propose a short table of PC-relative jumps for direct, fixed-width entry.

A single PUSH stores one byte per residue. No selector chains, zero-padded
hits or wrapping offsets are allowed. The ordinary verifier independently
checks every cell, guard, method binding and body path from the linked bytes.
"""
from collections import Counter

from . import bucket, fixed_placement, generate


def divisors(methods, weights):
    tags = [tag for tag, _, _ in methods.values()]
    if any(tag % 256 == 0 for tag in tags):
        return
    # If misses have no weight, larger tables have the same execution
    # cost and less room for short absolute PUSHes elsewhere in the body.
    misses = weights and any(count for tag, count in weights.items() if tag not in tags)
    for n in range(len(tags), 33):
        if len({tag % n for tag in tags}) == len(tags):
            yield n
            if not misses:
                break


def prefix(code):
    """Recognize a candidate for regeneration, without trusting its table."""
    if len(code) < 22 or not code.startswith(bytes.fromhex("5f3560e01c")):
        return None
    n = code[5] - 0x5f
    if 1 <= n <= 32 and code[6+n:17+n] == tail(n):
        return n
    return None


def tail(n):
    # DUP3 % n, align to least significant n bytes, BYTE, PC, ADD, JUMP.
    return bytes((0x60, n, 0x82, 0x06, 0x60, 32-n, 0x01, 0x1a, 0x58, 0x01, 0x56))


def _source(body, methods, names):
    # Replace POP VALUE in every ordinary header. Keep PUSH4 even when
    # the selector begins with a zero. Patch its four bytes after linking.
    source = body.source.copy()
    for name, (tag, count, _) in methods.items():
        gate = bucket.fixed_gate(names[name], tag, count).split()
        start = source.index(gate[0])
        if source[start:start+len(gate)] != gate:
            return None
        pos = start + gate.index("POP")
        source[pos:pos+2] = ["0xffffffff", "XOR", "VALUE", "OR"]
    return source


def link(body, methods, names, n, *, match=None):
    return next((image for image in variants(body, methods, names, (n,))
                 if match is None or image[0] == match), None)


def variants(body, methods, names, moduli):
    """Sort the entry blocks once. Relocate for each proposed table size."""
    tags = tuple(tag for tag, _, _ in methods.values())
    if any(tag % 256 == 0 for tag in tags):
        return
    moduli = [n for n in moduli if len({tag % n for tag in tags}) == len(tags)]
    if not moduli:
        return
    source = _source(body, methods, names)
    if source is None:
        return
    # Every method entry must be within 255 bytes of PC. Put long
    # fallthroughs and separate helpers behind the other entry points.
    groups = list(fixed_placement._blocks(source))
    if groups[-1][-1] not in ("JUMP", "STOP", "RETURN", "REVERT"):
        return
    labels = {v + ".landing:" for v in names.values()}
    groups.sort(key=lambda b: (b[0] not in labels, fixed_placement._measure(b, Counter())[0]))

    def relocate(order):
        prepared = generate.Image([op for b in order for op in b]).prepared().relocatable()
        for n in moduli:
            image = _relocate(prepared, methods, names, tags, n)
            if image is not None:
                yield image

    yield from relocate(groups)
    # A common exception handler can fit below the PUSH1 boundary
    # even if the final method extends past it. Only move whole blocks
    # with no fallthrough. The entry table still has to fit every arm.
    for i, block in enumerate(groups):
        if (block[0] not in labels and block[-1] == "REVERT"
                and source.count("@" + block[0][:-1]) >= 2):
            yield from relocate([block, *groups[:i], *groups[i+1:]])


def _relocate(prepared, methods, names, tags, n):
    pc = 14 + n
    # First rejection instruction is three bytes after PC.
    pre = bytes.fromhex("5f3560e01c") + bytes([95+n]) + bytes([3])*n + tail(n) + bucket.refusal(None)
    data, pos, targets = bucket.fixed_layout(prepared, methods, pre, names, reject_pc=pc+3)
    if len(data) > 24576 or max(targets.values()) > pc + 255:
        return None
    code = bytearray(pre + data[len(pre):])
    for tag, start in targets.items():
        code[6 + tag % n] = start - pc
        code[start+2:start+6] = tag.to_bytes(4, "big")
    # Logical Method.pc accounts for the six extra bytes before a body.
    arms = tuple((tag, targets[tag]+6, pos[names[name]+".body"], 4 + 32*count)
                 for name, (tag, count, _) in methods.items())
    return bytes(code), n, arms, "packed", tags
