"""Place heavily referenced Fixed blocks in the first 256 code bytes.

The proposal changes label order only. Neither a method entry nor an internal
continuation may cross a fallthrough edge. The normal linker prices both images,
then independent bytecode replay re-lifts every path from the selected image.
"""
from collections import Counter

from . import generate


def _blocks(ops):
    """Cut only after an unconditional transfer and before a labelled block."""
    ends = {"JUMP", "STOP", "RETURN", "REVERT"}
    start = 0
    for i, token in enumerate(ops):
        if i and token.endswith(":") and ops[i - 1] in ends:
            yield ops[start:i]
            start = i
    yield ops[start:]


def _measure(block, references):
    length = 0
    benefit = 0
    for op in block:
        if op.endswith(":"):
            benefit += references[op[:-1]]
        elif op in generate.OPS:
            length += 1
        elif op.startswith("@"):
            # Optimistic bound. The final cost comparison uses exact
            # widths at the relocation fixed point, including the router.
            length += 2
        else:
            length += len(generate.push(int(op, 0)))
    return length, benefit


def propose(image, names, *, guarded):
    """Knapsack over whole jump-delimited blocks, retaining a stable order.

    Use the shortest plausible linear prefix as a price estimate. For large
    interfaces the indexed prefix itself leaves no short targets. A final
    block that relies on the implicit STOP past the end always stays last.
    """
    if not image.source or "ALIGN2" in image.source or "TABLE" in image.source:
        return None
    capacity = 256 - (14 if guarded else 9) - 10 * len(names)
    if capacity <= 0:
        return None
    blocks = list(_blocks(image.source))
    refs = Counter(op[1:] for op in image.source if op.startswith("@"))
    refs.update(name + ".landing" for name in names.values())
    limit = len(blocks) - (image.source[-1] not in ("JUMP", "STOP", "RETURN", "REVERT"))
    # best[used] = (count of shortened immediate operands, chosen block indices)
    best = {0: (0, ())}
    for i, block in enumerate(blocks[:limit]):
        size, gain = _measure(block, refs)
        if not gain or size > capacity:
            continue
        for used, (value, picks) in tuple(best.items()):
            total = used + size
            if total <= capacity and value + gain > best.get(total, (-1, ()))[0]:
                best[total] = value + gain, (*picks, i)
    used = max(best, key=lambda n: (best[n][0], -n))
    selected = best[used][1]
    order = (*selected, *(i for i in range(len(blocks)) if i not in selected))
    if order == tuple(range(len(blocks))):
        return None
    return generate.Image([op for i in order for op in blocks[i]])
