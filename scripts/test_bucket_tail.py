"""Check optimal physical alignment without changing any selector chain."""
from itertools import permutations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backend"))
import bucket


def targets(counts):
    # Selector zero exercises the sized arm. Give every arm a distinct target.
    tags = [32 * i + k for k, n in enumerate(counts) for i in range(n)]
    return {t: 2000 + i for i, t in enumerate(tags)}


def check(counts, *, gate, fallback, absolute=False):
    base = 49 if absolute else 56 if gate else 48
    width = 1 if absolute else 4
    miss = bucket.refusal(fallback)
    cases = targets(counts)
    rows = {k: b"\x5b" + b"".join(bucket.branch(t, pc) for t, pc in cases.items() if t % 32 == k)
            + bytes([0x60, base, 0x56]) for k, n in enumerate(counts) if n}
    # Exhaustive independent oracle for these small fixtures.
    def assemble(order):
        result = bytearray(base) + miss
        table = [base // width] * 32
        for key in order:
            while len(result) % width:
                result.append(0)
            if len(result) // width >= 256:
                return None
            table[key] = len(result) // width
            result.extend(rows[key])
        return len(result), bytes(table), result[base:]

    def linked(compact):
        try:
            code = bucket.prefix(cases, fallback, "low", gate=gate, absolute=absolute,
                                 sized_arms=True, compact_tail=compact)
        except bucket.BranchOverflow:
            return None
        offset = 11 if gate else 6
        return len(code), code[offset:offset+32], code[base:]

    baseline = linked(False)
    assert baseline == assemble(rows)
    options = [v for order in permutations(rows) if (v := assemble(order)) is not None]
    best = linked(True)
    if not options:
        assert best is None
        return
    assert best in options and best[0] == min(v[0] for v in options)
    if baseline and best[0] == baseline[0]:
        assert best == baseline


if __name__ == "__main__":
    for counts in product(range(5), repeat=3):
        for gate, fallback in product((False, True), (None, 1024)):
            check(counts, gate=gate, fallback=fallback)
    for counts in [(17, 1, 2), (1, 2, 17), (23, 21, 10), (35, 65, 1), (52, 55, 70)]:
        for absolute in (False, True):
            check(counts, gate=True, fallback=1024, absolute=absolute)
    print("Bucket tail layout: 510 cases including padding ties, fallbacks and address overflow")
