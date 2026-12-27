"""Chooses between compiled forms of each routine by what the contract really costs.

The scheduler works with one price for a byte of code. That is only a guide: it
sees average paths, while a claim is about the worst one, and a higher price can
even give longer code. So every routine, a method or a shared function, is
compiled at several prices and gets the form that pays for itself. Linking takes
little time, so the combinations are measured as whole contracts.

The target is the sum of all claims and the cost of the code, spread over the
expected calls. The result for fewer calls is always a candidate, and no other
one may have a worse claim for any method. So more calls never raise a claim.

The same target decides before that which fields get no slot, see computed.py.
"""
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from copy import deepcopy
from dataclasses import replace
from itertools import repeat
from multiprocessing import get_context
import os

from . import codegen
from .computed import Needed
from .ir import IRError, TooLong

BYTE = 216              # gas for the creation of one byte of code, with its calldata
PRICES = 54, 200, 1000, 4320            # expected calls that set the price of a byte for the scheduler
RUNGS = 50, 200, 1000, 5000, 20000, 100000, 1000000
COPY, PULL = 9, 16      # bytes of a read of the code from one place, and the gas that it costs more than a PUSH
SMALL = 1000            # up to so many instructions a contract always tries such a place. Of 874 sources the longest that wins has 780
COLD = 2000             # a claim that grows by this much may stand for one more cold slot


def claims(out):
    """The gas claim of every method."""
    rows = {r["signature"]: r["gas"]["max"] for r in out.hints["methods"]}
    return rows | ({"receive": out.hints["receive"]["gas"]["max"]} if "receive" in out.hints else {})


def target(out, claims, options, runs):
    return sum(options.weights.get(m, 1)*c for m, c in claims.items() if c is not None) + BYTE*len(out.runtime)/runs


def reduce(program, options, library):
    """The program with as many computed fields as pay for themselves, one after another.

    No method may read one more cold slot than with the field in a slot. If the target is the same, the shorter creation
    wins, as for a field that only the constructor writes. A form that the compiler refuses is no candidate. The fields do
    not depend on the expected calls, which only choose between forms of the same program.
    """
    options = replace(options, runs=codegen.Options.runs, search=False)
    best, kept = codegen.compiled(program, options, None, library), {}
    while best.bare.others:
        before, found = claims(best), []
        for other in best.bare.others if None not in before.values() else ():
            try:
                out = codegen.compiled(other()[0], options, None, library)
            except IRError as exc:
                if isinstance(exc, Needed) and exc.limit:
                    kept[exc.table] = exc.line
                continue
            after = claims(out)
            if None not in after.values() and all(after[m] < before[m]+COLD for m in before):
                found.append(out)
        price = lambda x: (target(x, claims(x), options, options.runs), len(x.creation))
        out = min(found, key=price, default=best)
        if price(out) >= price(best):
            break
        best = out
    return replace(best.bare, others=(), kept=kept)


def length(program):
    """How many instructions the contract has before it is compiled. The time to compile it grows with them."""
    count = lambda nodes: sum(1+sum(map(count, n.blocks)) for n in nodes)
    return sum(count(x.body) for x in [*program.methods, *program.functions.values(), *([program.receive] if program.receive else [])])


def copied(out, runs):
    """The bytes that one place for all reads would save, for each fixed field for which it can pay."""
    saved = {}
    for _, width, (family, name, _) in out.holes:
        saved[family, name] = saved.get((family, name), -codegen.fixed.STEP)+width+1-COPY
    return {f: n for f, n in saved.items() if n*BYTE > PULL*runs}


def untried(out, options):
    """The fixed fields for which `gather` might have found something, but the contract is too long to try it by default."""
    return [] if options.search or length(out.bare) <= SMALL else sorted({name for _, name in copied(out, codegen.Options.runs)})


def gather(program, options, library):
    """The program whose code has one place for all reads of a fixed field, where this pays for itself.

    A copy from there takes 9 bytes and 19 gas, a PUSH 3 gas and the width of the field. Which one is cheaper depends on how
    often the compiler really writes the value, so both forms are measured. Like the computed fields, the choice does not
    depend on the expected calls. Each trial compiles the contract again, so a long one is left as it is unless the author
    asks for the search. The limit counts instructions and no seconds, since the code must not depend on the machine."""
    if not options.search and length(program) > SMALL:
        return program
    options = replace(options, runs=codegen.Options.runs, search=False)
    best, tried = None, set()
    while True:
        best = best or codegen.compiled(program, options, None, library)
        saved = {f: n for f, n in copied(best, options.runs).items() if f not in tried}
        if not saved:
            return best.bare
        tried.add(field := max(saved, key=lambda f: (saved[f], f)))
        out = codegen.compiled(replace(best.bare, rows=best.bare.rows | {field}), options, None, library)
        before, after = claims(best), claims(out)
        if [m for m, c in after.items() if c is None] == [m for m, c in before.items() if c is None] and \
                target(out, after, options, options.runs) < target(best, before, options, options.runs):
            best = out


def size(routine):
    """About as many bytes as the routine takes."""
    return sum(len(i) if isinstance(i, bytes) else i[2]+1 if i[0] == "hole" else {"ref": 3, "label": 1}.get(i[0], 0)
               for i in routine.items())


def routines(build):
    """Every routine at every price. A caller leaves room for the largest frame of each function."""
    options = [replace(build.options, runs=n, search=False) for n in PRICES]
    methods, shares, frames = {}, {}, {}
    workers = min(len(PRICES), os.cpu_count() or 1)
    with (ProcessPoolExecutor(workers, mp_context=get_context("fork")) if codegen.can_fork() else nullcontext()) as pool:
        def variants(compile_one, names):
            if pool is None:
                # Each task in the process pool gets a private copy of the build, including its temporary names.
                for name in names:
                    for option in options:
                        yield deepcopy(compile_one)(name, frames, option)
            else:
                yield from pool.map(compile_one, (name for name in names for _ in options),
                                    repeat(frames), options * len(names))

        for name in build.functions:
            shares[name] = list(variants(build.function, [name]))
            frames[name] = max(r.g.top for r in shares[name])
            build.ways[name] = max((r.source.through() for r in shares[name]), key=sum)
        work = variants(build.method, build.methods)
        for m in build.methods:
            methods[m] = [next(work) for _ in options]
    return methods, shares


def ladder(build):
    """The best contract and its claims for each rung up to the expected calls. None if no form can be deployed."""
    methods, shares = routines(build)
    parts = {(kind, name): rs for kind, group in (("method", methods), ("share", shares)) for name, rs in group.items()}
    sizes = {p: [size(r) for r in rs] for p, rs in parts.items()}
    weight = lambda m: build.options.weights.get(m, 1)
    forms, linked = range(len(PRICES)), {}
    build.shortest = float("inf")

    def link(pick, runs):
        """The contract with these forms and its claims. `runs` sets the price for tails that routines share."""
        key = tuple(pick.values()), runs
        if key not in linked:
            out = build.link({m: rs[pick["method", m]] for m, rs in methods.items()},
                             {f: rs[pick["share", f]] for f, rs in shares.items()}, replace(build.options, runs=runs).weight)
            build.shortest = min(build.shortest, len(out.runtime))
            linked[key] = out, claims(out)
        return linked[key]

    whole = [link(dict.fromkeys(parts, k), PRICES[k]) for k in forms]
    # What another form of one part alone changes. The sum of such changes is an estimate, the link then measures.
    base = dict.fromkeys(parts, 1)
    start = link(base, PRICES[1])[1]
    known = [m for m, c in start.items() if c is not None]
    change = lambda claims: {m: claims[m]-start[m] for m in known if claims[m] is not None}
    alone = [change(link(base | {p: k for p in parts if p[0] == "method"}, PRICES[1])[1]) for k in forms]
    gain = {p: [change(link(base | {p: k}, PRICES[1])[1]) if p[0] == "share" else {p[1]: alone[k].get(p[1], 0)}
                for k in forms] for p in parts}
    best = None
    for runs in [n for n in RUNGS if n <= max(build.options.runs, RUNGS[0])]:
        found = [best] if best else []

        def consider(xs):
            """Add what can be deployed and has no worse claim than the best contract for fewer calls."""
            fits = [x for x in xs if len(x[0].runtime) <= codegen.LIMIT]
            found.extend(x for x in fits if best is None or all(
                c is None or x[1][m] is not None and x[1][m] <= c for m, c in best[1].items()))
            return fits
        consider(whole)
        price = BYTE/runs
        while True:         # a higher price of a byte until the code can be deployed
            value = lambda p, k: (sum(weight(m)*d for m, d in gain[p][k].items()) + price*sizes[p][k], k)
            pick = {p: min(forms, key=lambda k: value(p, k)) for p in parts}
            if consider([link(pick, n) for n in {runs, PRICES[0], PRICES[1]}]) or price > 1000:
                break
            price *= 1.2
        if found:
            best = min(found, key=lambda x: target(*x, build.options, runs))
        yield runs, best


def choose(build):
    *_, (_, best) = ladder(build)
    if best is None:
        raise TooLong(f"{build.program.name}: the shortest runtime has {build.shortest:,} bytes, but at most "
                      f"{codegen.LIMIT:,} can be deployed", build.shortest)
    return best[0]
