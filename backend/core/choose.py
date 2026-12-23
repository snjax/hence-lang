"""Chooses between compiled forms of each routine by what the contract really costs.

The scheduler works with one price for a byte of code. That is only a guide: it
sees average paths, while a claim is about the worst one, and a higher price can
even give longer code. So every routine is compiled at several prices. Linking
takes little time, so many combinations can be measured as whole contracts.

The target is the sum of all claims and the cost of the code, spread over the
expected calls. The result for fewer calls is always a candidate, and no other
one may have a worse claim for any method. So more calls never raise a claim.
"""
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from multiprocessing import get_context
import os

from . import codegen
from .ir import IRError

BYTE = 216              # gas for the creation of one byte of code, with its calldata
PRICES = 54, 200, 1000, 4320            # expected calls that set the price of a byte for the scheduler
RUNGS = 50, 200, 1000, 5000, 20000, 100000, 1000000


def size(routine):
    """About as many bytes as the routine takes."""
    return sum(len(i) if isinstance(i, bytes) else {"ref": 3, "label": 1}.get(i[0], 0) for i in routine.items())


def routines(build):
    """Every routine at every price. A caller leaves room for the largest frame of each function."""
    options = [replace(build.options, runs=n, search=False) for n in PRICES]
    methods, shares, frames = {}, {}, {}
    with ProcessPoolExecutor(min(len(PRICES), os.cpu_count() or 1), mp_context=get_context("fork")) as pool:
        for name in build.functions:
            shares[name] = list(pool.map(build.function, [name]*len(options), [frames]*len(options), options))
            frames[name] = max(r.g.top for r in shares[name])
        work = {(m, k): pool.submit(build.method, m, frames, o) for m in build.methods for k, o in enumerate(options)}
        for m in build.methods:
            methods[m] = [work[m, k].result() for k in range(len(options))]
    return methods, shares


def ladder(build):
    """The best contract and its claims for each rung up to the expected calls. None if no form can be deployed."""
    methods, shares = routines(build)
    sizes = {m: [size(r) for r in rs] for m, rs in methods.items()}
    weights = build.options.weights
    linked = {}

    def link(pick, share, runs):
        """A whole contract: the form of each method, the form of all shared functions and the price for shared tails."""
        key = tuple(pick[m] for m in methods), share, runs
        if key not in linked:
            out = build.link({m: rs[pick[m]] for m, rs in methods.items()}, {f: rs[share] for f, rs in shares.items()},
                             replace(build.options, runs=runs).weight)
            rows = {r["signature"]: r["gas"]["max"] for r in out.hints["methods"]}
            if "receive" in out.hints:
                rows["receive"] = out.hints["receive"]["gas"]["max"]
            linked[key] = out, rows
        return linked[key]

    forms = range(len(PRICES))
    whole = {(k, s): link(dict.fromkeys(methods, k), s, PRICES[s]) for k in forms for s in (forms if shares else (k,))}
    best, build.shortest = None, min(len(out.runtime) for out, _ in whole.values())
    for runs in [n for n in RUNGS if n <= max(build.options.runs, RUNGS[0])]:
        def target(x):
            out, claims = x
            return sum(weights.get(m, 1)*c for m, c in claims.items() if c is not None) + BYTE*len(out.runtime)/runs
        found = [best] if best else []

        def consider(xs):
            """Add what can be deployed and has no worse claim than the best contract for fewer calls."""
            fits = [x for x in xs if len(x[0].runtime) <= codegen.LIMIT]
            found.extend(x for x in fits if best is None or all(
                c is None or x[1][m] is not None and x[1][m] <= c for m, c in best[1].items()))
            return fits
        consider(whole.values())
        for share in forms:
            price = BYTE/runs
            while True:         # a higher price of a byte until the code can be deployed
                cost = lambda m, k: (weights.get(m, 1)*(whole[k, share if shares else k][1][m] or 0) + price*sizes[m][k], k)
                pick = {m: min(forms, key=lambda k: cost(m, k)) for m in methods}
                mixed = [link(pick, share, n) for n in PRICES]
                build.shortest = min(build.shortest, *(len(out.runtime) for out, _ in mixed))
                if consider(mixed) or price > 1000:
                    break
                price *= 1.5
        if found:
            best = min(found, key=target)
        yield runs, best


def choose(build):
    *_, (_, best) = ladder(build)
    if best is None:
        raise IRError(f"{build.program.name}: the shortest runtime has {build.shortest:,} bytes, but at most "
                      f"{codegen.LIMIT:,} can be deployed")
    return best[0]
