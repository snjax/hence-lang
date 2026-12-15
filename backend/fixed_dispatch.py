"""Compare linked Fixed runtimes for a uniform mix of valid calls on Cancun.

Routing is a compiler hint. The ordinary Fixed checker still validates all
selected bytes, method destinations, arm guards and the constructor.
"""

from . import bucket, constructor


def supported(count):
    return 4 <= count <= 10


def deployment(code, plan):
    """Gas that varies with the image, for identical constructor inputs.

    Each extra argument adds exactly one word to both the copy and the
    initcode. Its transaction data charge and the constructor's stores cancel.
    """
    init = constructor.creation(code, **plan)
    copied = (len(code) + 31) // 32 + len(plan["types"])
    return (200 * len(code) + 16 * len(init) - 12 * init.count(0)
            + 2 * ((len(init) + 31) // 32) + 6 * copied + copied**2 // 512)


def hits(tags, mode, encoding):
    """Sum of routing gas, excluding the common lock check and arm prologues."""
    n = len(tags)
    if encoding.startswith("linear"):
        # Selector extraction, then 22 gas per comparison in declaration order.
        return 11 * n * (n + 2)
    total = bucket.score(tags, False, mode, sized_arms=True)["sum"]
    return total - 6 * n if encoding == "absolute" else total


def alternatives(tags, default, assemble):
    yield default
    yield assemble("high", 1)
    # Include collisions as a middle ground between linear and perfect tables,
    # while bounding the extra work on any individual indexed hit.
    for mode in bucket.MODES:
        if mode != default[1] and all(len(group) <= 2 for group in
                                      bucket.groups(tags, mode, sized_arms=True)):
            yield assemble(mode, 0)


def choose(tags, default, assemble, plan, calls, match_code):
    """Choose by deployment + N * average hit gas, breaking ties by hit gas.

    During package verification infer a possible N from the supplied runtime.
    Never load a routing plan, proof or cost model from the package.
    """
    plan = {k: v for k, v in plan.items() if k != "width"} if plan else dict(types=[], bindings=[])
    options = []
    for image in alternatives(tags, default, assemble):
        code, mode, _, encoding = image
        if len(code) <= 24576:
            options.append((len(tags) * deployment(code, plan), hits(tags, mode, encoding), image))
    if not options:
        raise ValueError("invalid runtime size")

    def winner(n):
        return min(options, key=lambda row: (row[0] + n * row[1], row[1]))[2]

    if calls is not None:
        return winner(calls)
    for cost, hit, image in options:
        if image[0] == match_code:
            # First integral N where this image beats all slower alternatives.
            # If a faster or tied one already wins there, it always will.
            n = max([0] + [-((d - cost) // (h - hit)) for d, h, _ in options if h > hit])
            if winner(n) == image:
                return image
    raise ValueError("runtime.hex differs from local compilation")
