"""Compare profile-guided routing with exhaustive search on small selector sets."""
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "backend"))
import bucket


def costs(order, mode, weights, fallback):
    groups = [[] for _ in range(32)]
    for tag in order:
        groups[bucket.index(mode, tag)].append(tag)
    dispatch = 42 if type(mode) is int else 40
    total = 0
    for tag, count in weights.items():
        group = groups[bucket.index(mode, tag)]
        paid = dispatch
        if tag in group:
            paid += 1 + 22 * (group.index(tag) + 1)
        else:
            if group:
                paid += 12 + 22 * len(group)
            if fallback is not None:
                paid += 19
        total += paid * count
    return total, max(map(len, groups))


def test(tags, mode, weights, empty=False, compact=False):
    targets = {tag: 512 + i for i, tag in enumerate(tags)}
    fallback = 512 + len(tags) if empty else None
    args = dict(gate=True, sized_arms=True, compact_tail=compact)
    head = bucket.prefix(targets, fallback, mode, **args)
    code = head.ljust(512, b"\0") + b"\x5b" * (len(tags) + 1)
    tuned = bucket.tune(code, targets, fallback, mode, weights, compact_tail=compact)
    assert tuned.targets == targets and tuned.fallback == fallback
    assert tuned.size == len(head) and tuned.code[len(head):] == code[len(head):]
    assert tuned.code.count(0) >= code.count(0)
    assert bucket.prefix(tuned.targets, fallback, tuned.mode, **args).ljust(len(head), b"\0") == tuned.code[:len(head)]
    # No use of the optimizer's ranking, cost tables or chain-length constraint.
    bound = costs(tags, mode, weights, fallback)[1]
    optimum = []
    for order in permutations(tags):
        for candidate in bucket.MODES:
            price, depth = costs(order, candidate, weights, fallback)
            if depth > bound:
                continue
            ordered = {tag: targets[tag] for tag in order}
            emitted = bucket.prefix(ordered, fallback, candidate, **args)
            zeros = emitted.count(0) + len(head) - len(emitted)
            if len(emitted) <= len(head) and zeros >= head.count(0):
                optimum.append((price, -zeros))
    price, depth = costs(tuned.targets, tuned.mode, weights, fallback)
    assert depth <= bound and (price, -tuned.code[:len(head)].count(0)) == min(optimum)
    return tuned


def invalid(*args):
    try:
        bucket.tune(*args)
    except ValueError:
        return
    raise AssertionError("accepted malformed table or profile")


def main():
    tags = [0x11000001, 0x22000002, 0x33000003]
    image = test(tags, 31, dict.fromkeys(tags, 2))
    assert image.mode == "high"
    for empty in (False, True):
        for compact in (False, True):
            # Include an exact fallback selector, unknown full-length input and
            # a truncated prefix matching a method with a zero low byte.
            tags = [0x81230000, 0x81230020, 0x81230040, 0x81230060]
            weights = {0: 3, 0x76540000: 11, tags[0]: 2, tags[-1]: 100}
            test(tags, "low", weights, empty, compact)
            test(tags, 13, {0: 500, tags[0]: 4, tags[-1]: 1}, empty, compact)
    args = image.code, image.targets, image.fallback, image.mode
    for profile in ({}, {1: 0}, {1: -1}, {2**32: 1}, {-1: 1}, {1: True}, {1: 1.5}):
        invalid(*args, profile)
    for code in (image.code[:512], b"\0" + image.code[1:], image.code[:512] + b"\0" + image.code[513:]):
        invalid(code, *args[1:], {1: 1})
    print("Bucket profiles matched exhaustive search on 9 tables, including misses and compact tails")


if __name__ == "__main__":
    main()
