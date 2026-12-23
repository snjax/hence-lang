#!/usr/bin/env python3
"""Compare the exact exchange of examples/core/Exchange.hence with the integer
arithmetic of the 2020 three-asset pool (experiment/curve/StableSwap3Pool.vy).
Exact integers only, no floating point. Usage: compare_stable.py [CASES] [SEED]"""
import random, sys
from collections import Counter

UNIT, PARTS, CAP = [1, 10**12, 10**12], 10**10, 10**30


def reached(x, a, d):
    """level(x) <= d"""
    q = 27 * x[0] * x[1] * x[2]
    return (3 * a * sum(x) + d) * q <= d**4 + 3 * a * d * q


def kept(x, a, d):
    """level(x) >= d"""
    q = 27 * x[0] * x[1] * x[2]
    return d**4 + 3 * a * d * q <= (3 * a * sum(x) + d) * q


def least(test, hi):
    while not test(hi):
        hi *= 2
    lo = -1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if test(mid) else (mid, hi)
    return hi


def old_d(x, a):
    s = d = sum(x)
    ann = 3 * a
    for _ in range(255):
        p = d
        for v in x:
            p = p * d // (3 * v)
        last, d = d, (ann * s + 3 * p) * d // ((ann - 1) * d + 4 * p)
        if abs(d - last) <= 1:
            return d
    return d


def old_y(x, j, a, d):
    ann, c, s = 3 * a, d, 0
    for k in range(3):
        if k != j:
            s += x[k]
            c = c * d // (3 * x[k])
    c = c * d // (3 * ann)
    b, y = s + d // ann, d
    for _ in range(255):
        last, y = y, (y * y + c) // (2 * y + b - d)
        if abs(y - last) <= 1:
            return y
    return y


def settle(gross, fee, share, j):
    if gross < 0:
        return None
    charge = gross * fee // PARTS
    return (gross - charge) // UNIT[j], charge * share // PARTS // UNIT[j]


def kind(result):
    return "fails" if result is None else "pays zero" if result[0] == 0 else "pays"


def main():
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    endings, bands, checked, falls = Counter(), {}, 0, 0
    for _ in range(cases):
        top = rng.choice([10**20, 10**24, 10**27, 10**30])
        native = [max(1, int(top * rng.choice([1, 1, rng.random(), rng.random() ** 4])) // u) for u in UNIT]
        x = [min(n * u, CAP) for n, u in zip(native, UNIT)]
        a = rng.choice([1, 10, 100, 2000, 5000, 10**6])
        i, j = rng.sample(range(3), 2)
        amount = rng.choice([0, 1, rng.randrange(1, 1000), int(native[i] * rng.random() ** 3)])
        if x[i] + amount * UNIT[i] > CAP:
            continue
        checked += 1
        fee, share = rng.choice([(0, 0), (4 * 10**6, 5 * 10**9), (10**8, 10**10)])
        z = [x[k] + (amount * UNIT[k] if k == i else 0) for k in range(3)]

        def at(y):
            return [y if k == j else z[k] for k in range(3)]

        d = least(lambda t: reached(x, a, t), sum(x))
        y = least(lambda t: kept(at(t), a, d), x[j])
        assert reached(x, a, d) and not reached(x, a, d - 1)
        assert kept(at(y), a, d) and not kept(at(y - 1), a, d)
        d0 = old_d(x, a)
        y0 = old_y(z, j, a, d0)
        exact, old = settle(max(x[j] - y, 0), fee, share, j), settle(x[j] - y0 - 1, fee, share, j)
        endings["zero input" if amount == 0 else "positive input", kind(exact), kind(old)] += 1
        skew = max(z) // min(min(z), y)
        band = next((b for b in (10**2, 10**4, 10**6) if skew < b), None)
        row = bands.setdefault(band, [0, 0, 0, 0, 0])
        row[0] += 1
        row[1] = max(row[1], abs(d0 - d))
        row[2] = max(row[2], abs(y0 - y))
        if exact and old:
            row[3] = max(row[3], exact[0] - old[0])
            row[4] = max(row[4], old[0] - exact[0])
        if old:
            # d - 1 is below the exact level, so this is certainly a decrease.
            falls += not kept(at(y0 + 1), a, d - 1)

    print(f"{checked} trades")
    print("input, exact, old: cases")
    for key, n in sorted(endings.items(), key=lambda r: -r[1]):
        print(f"  {', '.join(key)}: {n}")
    print("largest balance / smallest balance: cases, |D|, |y|, exact pays more by, old pays more by")
    for band in sorted(bands, key=lambda b: b or 10**99):
        print(f"  {'below ' + str(band) if band else 'above'}: {', '.join(map(str, bands[band]))}")
    print(f"old arithmetic certainly lowers the level before fees: {falls}")


if __name__ == "__main__":
    main()
