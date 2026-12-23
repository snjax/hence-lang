#!/usr/bin/env python3
"""Compare the proved solver bounds of Hence/Core/Math with exact integer runs.

Every case runs the loop of Newton.maximum or Newton.minimum on extreme and random
inputs, checks the exact answer, and reports rounds and the largest intermediates.
The bound comes from the recurrence that Lean checks in `covers`.
"""
import argparse
import random
import time
from math import prod

W = 2**64


def shrink(k, K, L, e):
    return min(e - 1, 1 + e * (K * e * W + 2 * (L + e)) // (2 * (L + e) * W),
               e + 1 - e * W // (k * (W + 1)))


def bound(k, K, R, bits):
    """Least N accepted by `covers k K W R bits N`, plus the final round."""
    worst = 0
    for i in range(bits):
        e, n = min((R - 1) * 2 ** (i + 1), 2**bits), 0
        while e:
            e, n = shrink(k, K, 2**i, e), n + 1
        worst = max(worst, n)
    return worst + 1


def ev(p, x):
    r = 0
    for c in reversed(p):
        r = r * x + c
    return r


def slope(p, x):
    r = 0
    for i in range(len(p) - 1, 0, -1):
        r = r * x + i * p[i]
    return r


class Peak(dict):
    def see(self, name, value):
        self[name] = max(self.get(name, 0), value.bit_length())


def solve(p, m, c, x, peak):
    """max z with p(z) <= m*z + c, from an upper bound x."""
    rounds = 0
    while ev(p, x) > m * x + c:
        gap, d = ev(p, x) - m * x - c, slope(p, x) - m
        peak.see("excess", gap)
        peak.see("slope", d)
        s = max(0, d.bit_length() - 65)
        top, low = gap >> s, (d >> s) + (1 if s else 0)
        peak.see("dividend", top)
        x -= max(1, top // low)
        rounds += 1
    return x, rounds


def start(p, m, c, x):
    """Keep x if x/2 is feasible, otherwise bisect the exponent. Returns the probes used."""
    ok = lambda z: ev(p, z) <= m * z + c
    if ok(x) or ok(x // 2):
        return x, 2
    if not ok(1):
        return 1, 3
    lo, hi, probes = 0, x.bit_length(), 3
    while hi - lo > 1:
        mid = (lo + hi) // 2
        probes += 1
        if ok(1 << mid):
            lo = mid
        else:
            hi = mid
    return min(x, 2 << lo), probes


def value(rng, bits):
    kind = rng.randrange(4)
    if kind == 0:
        return rng.choice((1, 2, 3, 2**bits - 1, 2**(bits - 1)))
    if kind == 1:
        return max(1, 2 ** rng.randrange(bits) + rng.randrange(-2, 3))
    return rng.randrange(1, 2 ** rng.randrange(1, bits + 1))


def level(xs, a):
    n, q = len(xs), len(xs) ** len(xs) * prod(xs)
    return [0, a * q] + [0] * (n - 1) + [1], q, a * sum(xs) * q


def reserve(rest, a, d):
    n = len(rest) + 1
    q = n**n * prod(rest)
    return [1, (a * sum(rest) + d) * q, a * q], a * d * q, d ** (n + 1)


def curve_d(xs, a):
    """The historical iteration with its rounding and 255 rounds, unbounded words."""
    n, s = len(xs), sum(xs)
    d = s
    for i in range(255):
        q = d
        for x in xs:
            q = q * d // (n * x)
        below = (a - 1) * d + (n + 1) * q
        if below == 0:
            return None, i + 1
        new = (a * s + n * q) * d // below
        if abs(new - d) <= 1:
            return new, i + 1
        d = new
    return d, 256


def report(name, proved, rounds, peak, runs, extra=""):
    ok = "ok" if rounds <= proved else "BOUND VIOLATED"
    print(f"{name:26} runs {runs:6}  rounds {rounds:3} <= {proved:3} {ok:3} "
          f"excess {peak.get('excess', 0):4}  slope {peak.get('slope', 0):4}  "
          f"dividend {peak.get('dividend', 0):4} bits  {extra}")
    return rounds <= proved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, default=5, help="time per family")
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    good = True

    def timed():
        end = time.monotonic() + args.seconds
        while time.monotonic() < end:
            for _ in range(20):
                yield

    def exact(p, m, c, x):
        assert ev(p, x) <= m * x + c and ev(p, x + 1) > m * (x + 1) + c

    for n, bits, amp in ((2, 112, 2**22), (3, 112, 2**22), (4, 90, 2**22)):
        near, plain, peak, runs = 0, 0, Peak(), 0
        ypeak, ynear, yplain, probes = Peak(), 0, 0, 0
        gap, slow, ratio, dead = (-1, None), 0, 0, None
        for _ in timed():
            runs += 1
            xs = [value(rng, bits) for _ in range(n)]
            a = rng.choice((1, 2, n, 200 * n, amp - 1, rng.randrange(1, amp)))
            p, m, c = level(xs, a)
            s = sum(xs)
            x0, used = start(p, m, c, s)
            probes = max(probes, used)
            d, r = solve(p, m, c, x0, peak)
            exact(p, m, c, d)
            near = max(near, r)
            plain = max(plain, solve(p, m, c, s, Peak())[1])
            ratio = max(ratio, s // max(d, 1))
            old, count = curve_d(xs, a)
            slow = max(slow, count)
            if old is None:
                dead = dead or (xs, a, d)
            elif d >= 10**18 and a >= n and abs(old - d) * 10**6 // d > gap[0]:
                gap = (abs(old - d) * 10**6 // d, (xs, a, d, old, count))
            if d == 0:
                continue
            rest = [xs[0] + value(rng, bits)] + xs[2:]
            p, m, c = reserve(rest, a, d)
            assert ev(p, xs[1]) > m * xs[1] + c, "the old reserve must be a valid start"
            y0, _ = start(p, m, c, xs[1])
            y, r = solve(p, m, c, y0, ypeak)
            exact(p, m, c, y)
            ynear = max(ynear, r)
            yplain = max(yplain, solve(p, m, c, xs[1], Peak())[1])
        width = (n * 2**bits).bit_length()
        good &= report(f"StableSwap D, n={n}", bound(n + 1, n, 2, width), near, peak, runs,
                       f"start probes {probes}, from the sum {plain} rounds, S/D < 2^{ratio.bit_length()}")
        good &= report(f"StableSwap y, n={n}", bound(2, 2, 2, width), ynear, ypeak, runs,
                       f"from the old reserve {yplain} rounds")
        xs, a, d, old, count = gap[1]
        print(f"  historical D, n={n}, exact D >= 10^18: worst relative error {gap[0] / 1e4:.4f}% at "
              f"reserves={xs} a={a}: exact {d}, historical {old} after {count} rounds. "
              f"Most rounds {slow} (256 means no convergence)")
        if dead:
            print(f"  historical D, n={n}: division by zero at reserves={dead[0]} a={dead[1]}, exact {dead[2]}")

    families = (
        ("square root", 2, 1, 256, lambda v: ([0, 0, 1], 0, v(256))),
        ("cube root", 3, 2, 256, lambda v: ([0, 0, 0, 1], 0, v(256))),
        ("constant product", 1, 0, 256, lambda v: ([1, v(112)], 0, v(224))),
        ("weighted 80/20", 4, 3, 128, lambda v: ([1, 0, 0, 0, v(112)], 0, v(400))),
        ("cubic x^3y+xy^3", 3, 2, 128,
         lambda v: (lambda x, k: ([1, x**3, 0, x], 0, k))(v(100), v(400))),
        ("general quadratic", 2, 2, 256, lambda v: ([0, 0, v(100)], v(256), v(400))),
    )
    for name, k, K, bits, make in families:
        peak, most, runs, probes = Peak(), 0, 0, 0
        for _ in timed():
            p, m, c = make(lambda b: value(rng, b))
            top = 2**bits - 1
            if ev(p, top) <= m * top + c:
                continue
            runs += 1
            x0, used = start(p, m, c, top)
            probes = max(probes, used)
            x, r = solve(p, m, c, x0, peak)
            exact(p, m, c, x)
            most = max(most, r)
        good &= report(name, bound(k, K, 2, bits), most, peak, runs, f"start probes {probes}")
    print("start at S < 2^114 without probes, proved rounds:",
          {n: bound(n + 1, n, 2**114, 114) for n in (2, 3, 4)})
    raise SystemExit(0 if good else 1)


if __name__ == "__main__":
    main()
