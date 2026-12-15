"""Compare linked Fixed runtimes for a forecast mix of selector hits on Cancun.

Routing is a compiler hint. The ordinary Fixed checker still validates all
selected bytes, method destinations, arm guards and the constructor.
"""

from . import bucket, constructor


def supported(count):
    # The wide linear fallback has a one-byte shared rejection PC.
    return 1 <= count and 10 + count * 11 < 256


def deployment(code, plan):
    """Gas that varies with the image, for identical constructor inputs.

    Each extra argument adds exactly one word to both the copy and the
    initcode. Its transaction data charge and the constructor's stores cancel.
    """
    init = constructor.creation(code, **plan)
    copied = (len(code) + 31) // 32 + len(plan["types"])
    return (200 * len(code) + 16 * len(init) - 12 * init.count(0)
            + 2 * ((len(init) + 31) // 32) + 6 * copied + copied**2 // 512)


def profile(methods, weights):
    """Map public names to selectors. Omitted names have zero weight."""
    if not isinstance(weights, dict) or not weights or any(
            type(n) is not int or n < 0 for n in weights.values()) or not any(weights.values()):
        raise ValueError("expected nonnegative integer call weights with positive total")
    for name in weights:
        if name not in methods:
            raise ValueError(f"unknown Fixed method in call weights: {name!r}")
    if not supported(len(methods)):
        raise ValueError("call weights require 1–22 Fixed methods")
    return {tag: weights.get(name, 0) for name, (tag, _, _) in methods.items()}


def hits(tags, mode, encoding, weights=None):
    """Weighted routing gas, excluding the common lock check and arm prologues."""
    if encoding.startswith("linear"):
        # Selector extraction, then 22 gas per comparison in dispatch order.
        return sum((11 + 22 * i) * (1 if weights is None else weights[tag])
                   for i, tag in enumerate(tags, 1))
    total = bucket.score(tags, False, mode, weights, sized_arms=True)["sum"]
    n = len(tags) if weights is None else sum(weights.values())
    return total - 6 * n if encoding == "absolute" else total


def linear_order(code, tags):
    """Guess a permutation from a linear prefix for independent recompilation.

    Only take selector order as a hint. Jump targets, guards and bodies must
    be generated locally and the complete image must match byte for byte.
    """
    for size in (10, 11):  # DUP1 PUSH4 EQ PUSH1/2 JUMPI
        end = 10 + size * len(tags)
        if len(code) >= end and code[3] == end:
            order = [int.from_bytes(code[i+2:i+6], "big") for i in range(10, end, size)]
            if set(order) == set(tags):
                return order
    return None


def chain_order(tags, mode, *, weights=None, code=None, reference=None):
    """Reorder comparisons only within each chain, keeping interleaving canonical.

    Use the locally compiled table to locate selector literals on replay.
    Never read addresses, opcodes, or bucket membership from the candidate.
    """
    if code is not None and len(code) != len(reference):
        return None
    ordered = list(tags)
    positions = {tag: i for i, tag in enumerate(tags)}
    for k, group in enumerate(bucket.groups(tags, mode, sized_arms=True)):
        if len(group) < 2:
            continue
        if weights is not None:
            ranked = sorted(group, key=lambda t: -weights[t])
        else:
            scale = 1 if reference[3] == 49 else 4
            # JUMPDEST + (DUP1 PUSH4 selector EQ PUSH2 dest JUMPI)*
            pc = scale * reference[11 + k] + 3
            ranked = [int.from_bytes(code[i:i+4], "big")
                      for i in range(pc, pc + 11 * len(group), 11)]
            if set(ranked) != set(group):
                return None
        for before, after in zip(group, ranked):
            ordered[positions[before]] = after
    return ordered


def alternatives(tags, default, assemble):
    yield default
    if len(tags) <= 3:
        return
    yield assemble("high", 1)
    # Include collisions as a middle ground between linear and perfect tables,
    # while bounding the extra work on any individual indexed hit.
    for mode in bucket.MODES:
        if mode != default[1] and all(len(group) <= 2 for group in
                                      bucket.groups(tags, mode, sized_arms=True)):
            yield assemble(mode, 0)


def choose(tags, default, assemble, plan, calls, match_code, weights=None):
    """Choose by deployment + N * average hit gas, breaking ties by hit gas.

    During package verification, recover only the selector order and infer
    an admissible layout, returning None on mismatch so the linker may
    try another body. No profile or proof is loaded from the package.
    """
    plan = {k: v for k, v in plan.items() if k != "width"} if plan else dict(types=[], bindings=[])
    options = []
    for image in alternatives(tags, default, assemble):
        code, mode, _, encoding, _ = image
        if len(code) <= 24576:
            options.append((len(tags) * deployment(code, plan), hits(tags, mode, encoding), image))
    if not options:
        raise ValueError("invalid runtime size")

    def winner(n):
        return min(options, key=lambda row: (row[0] + n * row[1], row[1]))[2]

    def eligible(cost, hit, image):
        # First integral N where this image beats all slower alternatives.
        # If a faster or tied one already wins there, it always will.
        n = max([0] + [-((d - cost) // (h - hit)) for d, h, _ in options if h > hit])
        return winner(n) == image

    if weights is not None:
        # Sorting within each chain is optimal for its fixed layout.
        # No target or instruction width changes, so deployment cost is stable.
        volume = sum(weights.values())
        ranked_options = []
        for row in options:
            image = row[2]
            if image != default and not eligible(*row):
                continue
            linear = image[3].startswith("linear")
            ranked = (sorted(tags, key=lambda t: -weights[t]) if linear
                      else chain_order(tags, image[1], weights=weights))
            if ranked != tags:
                image = assemble(image[1], int(linear), ranked)
            code, mode, _, encoding, order = image
            hit = hits(order, mode, encoding, weights)
            ranked_options.append((volume * deployment(code, plan) + calls * hit, hit, image))
        return min(ranked_options, key=lambda row: row[:2])[2]
    if calls is not None:
        return winner(calls)
    for row in options:
        image = row[2]
        if image != default and not eligible(*row):
            continue
        linear = image[3].startswith("linear")
        order = (linear_order(match_code, tags) if linear
                 else chain_order(tags, image[1], code=match_code, reference=image[0]))
        if order and order != tags:
            image = assemble(image[1], int(linear), order)
        if image[0] == match_code:
            return image
    return None
