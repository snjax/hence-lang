"""Compare linked Fixed runtimes for a forecast mix of selectors on Cancun.

Routing is a compiler hint. The ordinary Fixed checker still validates all
selected bytes, method destinations, arm guards and the constructor.
"""

from functools import cache
import re

from . import bucket, constructor


class RuntimeTooLarge(ValueError):
    """No eligible layout fits EIP-170."""


def supported(count):
    # Scaled tables have 32 buckets, each with four fixed bytes and at
    # most three padding bytes. 60 + 11*64 + 7*32 fits below PC 1024.
    return 1 <= count <= 64


def linear_fits(count):
    # The shared rejection PC in the linear prefix must fit a PUSH1.
    return 10 + count * 11 < 256


def deployment(code, plan):
    """Gas that varies with the image, for identical constructor inputs.

    Each extra argument adds exactly one word to both the copy and the
    initcode. Its transaction data charge and the constructor's stores cancel.
    """
    if not plan:
        plan = dict(types=[], bindings=[])
    elif "width" in plan:
        plan = {k: v for k, v in plan.items() if k != "width"}
    init = constructor.creation(code, **plan)
    copied = (len(code) + 31) // 32 + len(plan["types"])
    return (200 * len(code) + 16 * len(init) - 12 * init.count(0)
            + 2 * ((len(init) + 31) // 32) + 6 * copied + copied**2 // 512)


def profile(methods, weights):
    """Map public names and exact, non-method selectors to weights."""
    if not isinstance(weights, dict) or not weights or any(
            type(n) is not int or n < 0 for n in weights.values()) or not any(weights.values()):
        raise ValueError("expected nonnegative integer call weights with positive total")
    if not supported(len(methods)):
        raise ValueError("call weights require 1–64 Fixed methods")
    known = {tag: name for name, (tag, _, _) in methods.items()}
    counts = {tag: weights.get(name, 0) for tag, name in known.items()}
    for key, count in weights.items():
        if key in methods:
            continue
        if not isinstance(key, str) or not re.fullmatch(r"0x[0-9a-fA-F]{8}", key):
            raise ValueError(f"unknown Fixed method in call weights: {key!r}")
        tag = int(key, 16)
        if tag in known:
            raise ValueError(f"selector {key} is a known method: use --call-weight {known[tag]}=N")
        if tag in counts:
            raise ValueError(f"duplicate selector in call weights: {key}")
        counts[tag] = count
    return counts


def hits(tags, mode, encoding, weights=None):
    """Weighted routing gas, excluding the common lock check and arm prologues."""
    if encoding == "packed":
        return 54 * (len(tags) if weights is None else sum(weights[tag] for tag in tags))
    if encoding.startswith("linear"):
        # Selector extraction, then 22 gas per comparison in dispatch order.
        return sum((11 + 22 * i) * (1 if weights is None else weights[tag])
                   for i, tag in enumerate(tags, 1))
    # The candidate has already been assembled. Do not emit a second
    # dummy prefix just to recover the sum of hit costs.
    prices, _, _ = bucket.costs(tags, False, mode, sized_arms=True)
    total = bucket.weighted_hits(prices, weights)
    n = len(tags) if weights is None else sum(weights[tag] for tag in tags)
    return total - 6 * n if encoding in ("absolute", "sizedAbsolute") else total


def routing(tags, mode, encoding, weights, *, arms=None):
    """Include misses up to the common reject JUMPDEST.

    Use the CALLDATALOAD selector (right-padded with zeros). A recognized
    selector always takes its hit path, even if the arm then rejects.
    """
    total = hits(tags, mode, encoding, weights)
    misses = weights.keys() - set(tags)
    if not misses:
        return total
    if encoding == "packed":
        if arms is None:
            raise ValueError("packed misses require arm widths")
        prices = {tag % mode: 54 + price for tag, price in header_prices(arms).items()}
        return total + sum(weights[tag] * prices.get(tag % mode, 47) for tag in misses)
    if encoding.startswith("linear"):
        return total + (11 + 22 * len(tags)) * sum(weights[tag] for tag in misses)
    chains = bucket.groups(tags, mode, sized_arms=True)
    # Indexed entry through JUMP. Absolute addresses save PUSH1 + SHL.
    entry = (42 if type(mode) is int else 40) - (6 if encoding in ("absolute", "sizedAbsolute") else 0)
    for tag in misses:
        length = len(chains[bucket.index(mode, tag)])
        # Empty cells point at reject directly. Occupied chains pay DEST,
        # every comparison, then PUSH1 reject + JUMP.
        total += weights[tag] * (entry + (12 + 22 * length if length else 0))
    return total


def worst(tags, mode, encoding, *, arms=None):
    """Largest routing charge for any selector, down to (but excluding) its landing.

    The final linear equality costs the same on a hit and on a miss. In
    an occupied bucket a miss adds one PUSH + JUMP after the last comparison.
    A four-byte non-method selector exists for each reachable bucket.
    """
    if encoding == "packed":
        if arms is None:
            raise ValueError("packed misses require arm widths")
        return 54 + max(header_prices(arms).values())
    if encoding.startswith("linear"):
        return 11 + 22 * len(tags)
    _, misses, _ = bucket.costs(tags, False, mode, sized_arms=True)
    return max(misses) - (6 if encoding in ("absolute", "sizedAbsolute") else 0)


def header_prices(arms, encoding=None):
    """Gas from a hit landing through the size/value checks, excluding body.

    A selector ending in zero can also match short, right-padded calldata.
    Only a merged nonempty header subsumes the separate size check.
    """
    result = {}
    for tag, _, _, width in arms:
        merged = encoding == "sizedAbsolute" and width > 4
        result[tag] = (29 if width > 4 else 18) + (22 if tag % 256 == 0 and not merged else 0)
    return result


def _lines(tags, mode, encoding):
    if encoding.startswith("linear"):
        return 11, [tags]
    base = (37 if type(mode) is int else 35) + (6 if encoding == "indexed" else 0)
    return base, bucket.groups(tags, mode, sized_arms=True)


def header_peak(tags, mode, encoding, arms, *, reorder=False):
    """Worst charge through a valid header or to the common miss landing."""
    peak = worst(tags, mode, encoding, arms=arms)
    if encoding == "packed":
        return peak
    prices = header_prices(arms, encoding)
    base, lines = _lines(tags, mode, encoding)
    for line in lines:
        # Putting more expensive landings first minimizes the maximum by
        # pairwise exchange. No change to the set or cost of misses.
        costs = [prices[tag] for tag in line]
        if reorder:
            costs.sort(reverse=True)
        for rank, cost in enumerate(costs, 1):
            peak = max(peak, base + 22 * rank + cost)
    return peak


def rank_headers(tags, mode, encoding, arms, weights, minimax):
    """Minimize weighted routing, optionally under the optimal peak bound."""
    prices = header_prices(arms, encoding)
    base, lines = _lines(tags, mode, encoding)
    bound = header_peak(tags, mode, encoding, arms, reorder=True) if minimax else None
    ordered = list(tags)
    positions = {tag: i for i, tag in enumerate(tags)}
    for line in lines:
        pending = list(line)
        # Fill the last position with the least frequent eligible selector.
        # Swapping the previous occupant earlier cannot violate the bound.
        for rank in range(len(line), 0, -1):
            feasible = (t for t in pending if bound is None or base + 22 * rank + prices[t] <= bound)
            chosen = min(feasible, key=lambda t: (weights[t], prices[t], -positions[t]))
            ordered[positions[line[rank-1]]] = chosen
            pending.remove(chosen)
    return ordered


def linear_widths(code, count, *, guarded=True):
    """Read only structural hints. Never trust a destination from this image."""
    pc = 10 if guarded else 5
    widths = []
    for _ in range(count):
        if code[pc:pc+2] != b"\x80\x63" or pc + 7 >= len(code) or code[pc+7] not in (0x60, 0x61):
            return ()
        width = code[pc+7] - 0x5f
        widths.append(width)
        pc += 9 + width
    if pc > len(code) or (guarded and code[3] != pc):
        return ()
    return tuple(widths)


def linear_order(code, tags, *, guarded=True):
    """Guess a permutation from a linear prefix for independent recompilation.

    Only take selector order as a hint. Jump targets, guards and bodies must
    be generated locally and the complete image must match byte for byte.
    """
    pc = 10 if guarded else 5
    order = []
    for width in linear_widths(code, len(tags), guarded=guarded):
        order.append(int.from_bytes(code[pc+2:pc+6], "big"))
        pc += 9 + width
    return order if set(order) == set(tags) else None


def chain_order(tags, mode, *, weights=None, code=None, reference=None, guarded=True, absolute=False):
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
            scale = 1 if absolute else 4
            # JUMPDEST + (DUP1 PUSH4 selector EQ PUSH2 dest JUMPI)*
            pc = scale * reference[(11 if guarded else 6) + k] + 3
            ranked = [int.from_bytes(code[i:i+4], "big")
                      for i in range(pc, pc + 11 * len(group), 11)]
            if set(ranked) != set(group):
                return None
        for before, after in zip(group, ranked):
            ordered[positions[before]] = after
    return ordered


class Pricing:
    """Share the ABI and forecast across one search, never between builds.

    Routing costs depend on selectors and widths, not the PCs of a specific
    body. Relocation, size limits and winner selection still run for each body.
    """

    def __init__(self, methods, plan, call_weights):
        tags = [tag for tag, _, _ in methods.values()]
        arms = [(tag, None, None, 4 + 32 * n) for tag, n, _ in methods.values()]
        self.weights = None if call_weights is None else profile(methods, call_weights)
        weights = self.weights or dict.fromkeys(tags, 1)
        self.mode = cache(bucket.choose)
        self.depth = cache(lambda mode: max(map(len, bucket.groups(tags, mode, sized_arms=True))))
        self.hits = cache(lambda mode, enc: hits(tags, mode, enc))
        self.worst = cache(lambda mode, enc: worst(tags, mode, enc))
        self.peak = cache(lambda mode, enc: header_peak(tags, mode, enc, arms, reorder=True))

        @cache
        def rank(mode, enc, price_headers, minimax):
            if price_headers:
                return rank_headers(tags, mode, enc, arms, weights, minimax)
            if enc.startswith("linear"):
                return sorted(tags, key=lambda t: -weights[t])
            return chain_order(tags, mode, weights=weights)

        @cache
        def route(order, mode, enc, price_headers, minimax):
            cost = routing(order, mode, enc, weights)
            peak = (header_peak(order, mode, enc, arms) if price_headers
                    else worst(order, mode, enc)) if minimax else 0
            return cost, peak

        # The constructor embeds the runtime length and appends the exact
        # bytes. Replace each zero with a nonzero byte for 16 - 4 more gas.
        @cache
        def base(size):
            return deployment(bytes(size), plan)

        self.rank = rank
        self.route = route
        self.deploy = lambda code: base(len(code)) + 12 * (len(code) - code.count(0))


def alternatives(tags, default, assemble, prices, *, hybrid=False):
    yield default
    # For three methods even a perfect table loses on uniform hits, but
    # can beat the final linear comparison. A two-method chain always wins.
    tiny = len(tags) <= 3
    if tiny and not (hybrid and len(tags) == 3):
        return
    small = linear_fits(len(tags))
    if small and not tiny:
        yield assemble("high", 1)
    # Include collisions as a middle ground between linear and perfect tables,
    # while bounding the extra work on any individual indexed hit. Larger
    # ABIs can trade selectors per bucket for fewer JUMPDESTs and less padding.
    depth = 2 if small and not hybrid else 8
    for mode in bucket.MODES:
        if (tiny or mode != default[1]) and prices.depth(mode) <= depth:
            yield assemble(mode, 0)


def choose(tags, default, assemble, prices, calls, match_code, *, guarded=True, hybrid=False, minimax=False,
           price_headers=False):
    """Choose by deployment + N * average routing gas, breaking ties by routing gas.

    During package verification, recover only the selector order and infer
    an admissible layout, returning None on mismatch so the linker may
    try another body. No profile or proof is loaded from the package.
    """
    weights = prices.weights
    options = []
    # Compare short linear chains inside a bucket even for small ABIs
    # when a caller supplies a nonuniform profile. Uniform prices cannot
    # rule out a cheap small table that separates only the hot methods.
    check_peak = minimax or match_code is not None
    deep = check_peak or (hybrid and weights is not None and len(tags) > 3)
    for image in alternatives(tags, default, assemble, prices, hybrid=deep):
        code, mode, _, encoding, _ = image
        if len(code) <= 24576:
            options.append((len(tags) * prices.deploy(code), prices.hits(mode, encoding), image))
    if not options:
        raise RuntimeTooLarge("invalid runtime size")

    def additional(image):
        return deep and image != default and not image[3].startswith("linear") and prices.depth(image[1]) > 2

    # Preserve the historical tie-break even on replay, when the search
    # also considers minimax-only layouts with three methods.
    classic = ([row for row in options if row[2] == default or len(tags) > 3 and not additional(row[2])]
               if deep and linear_fits(len(tags)) else options)

    def winner(n, rows=classic):
        return min(rows, key=lambda row: (row[0] + n * row[1], row[1]))[2]

    def can_win(cost, hit, image, rows):
        # First integral N where this image beats all slower alternatives.
        # If a faster or tied one already wins there, it always will.
        n = max([0] + [-((d - cost) // (h - hit)) for d, h, _ in rows if h > hit])
        return winner(n, rows) == image

    # A table minimizing the longest chain can lose the uniform-cost
    # comparison for every N. Admit its own canonical winners on replay.
    fastest = []
    fastest_headers = []
    if check_peak and linear_fits(len(tags)):
        peaks = [prices.worst(image[1], image[3]) for _, _, image in options]
        bound = min(peaks)
        fastest = [row for row, peak in zip(options, peaks) if peak == bound]

        if price_headers or match_code is not None:
            peaks = [prices.peak(image[1], image[3])
                     for _, _, image in options]
            bound = min(peaks)
            fastest_headers = [row for row, peak in zip(options, peaks) if peak == bound]

    def eligible(cost, hit, image):
        if not linear_fits(len(tags)) or additional(image):
            return True
        return (can_win(cost, hit, image, classic)
                or (bool(fastest) and can_win(cost, hit, image, fastest))
                or (bool(fastest_headers) and can_win(cost, hit, image, fastest_headers)))

    if (minimax or price_headers) and weights is None:
        weights = dict.fromkeys(tags, 1)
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
            ranked = prices.rank(image[1], image[3], price_headers, minimax)
            if ranked != tags:
                image = assemble(image[1], int(linear), ranked)
            code, mode, _, encoding, order = image
            cost, peak = prices.route(order, mode, encoding, price_headers, minimax)
            ranked_options.append((peak, volume * prices.deploy(code) + calls * cost, cost, image))
        return min(ranked_options, key=lambda row: row[:3])[3]
    if calls is not None:
        return winner(calls)
    for row in options:
        image = row[2]
        if image != default and not eligible(*row):
            continue
        linear = image[3].startswith("linear")
        order = (linear_order(match_code, tags, guarded=guarded) if linear
                 else chain_order(tags, image[1], code=match_code, reference=image[0],
                                  guarded=guarded, absolute=image[3] == "absolute"))
        if order and order != tags:
            image = assemble(image[1], int(linear), order)
        if image[0] == match_code:
            return image
    return None


def prefer_direct(shared, direct, methods, plan, calls, weights, savings, *, minimax=False,
                  price_headers=False):
    """Compare linked images, including the forecast's hit and miss paths.

    The savings are per completed method. A known selector that fails its
    argument/ETH checks earlier still counts as a hit for this estimate.
    """
    if minimax:
        # Different bodies can leave different headroom under EIP-170.
        def peak(image):
            _, mode, arms, encoding, tags = image
            return header_peak(tags, mode, encoding, arms) if price_headers else worst(tags, mode, encoding, arms=arms)
        a, b = peak(shared), peak(direct)
        if a != b:
            return b < a
    delta = deployment(direct[0], plan) - deployment(shared[0], plan)
    if calls is None and weights is None:
        # Do not spend extra bytes or deployment gas in the default profile.
        # Both candidates use the default router, with identical hit costs.
        return len(direct[0]) <= len(shared[0]) and delta <= 0
    counts = (profile(methods, weights) if weights is not None
              else {tag: 1 for tag, _, _ in methods.values()})
    volume = sum(counts.values())
    if calls is None:
        calls = volume

    def cost(image):
        _, mode, arms, encoding, order = image
        return routing(order, mode, encoding, counts, arms=arms)

    saved = cost(shared) - cost(direct) + sum(counts[methods[name][0]] * gas
                                               for name, gas in savings.items())
    return (delta * volume - calls * saved, -saved) < (0, 0)
