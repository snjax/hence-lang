"""Profile Market rebuilds after a DSL edit without touching the certificate cache.

With no arguments, report the impact of Exchange.fem on the current Market
imports. Supply a Lake build log for approximate timings, or use --measure
998 1000 on a warm local build for a controlled, isolated benchmark. Limit
the benchmark with repeatable --target, e.g. --target IR.Auto.ServiceFirstIssue
--target DSL.Exchange.Fee. Timings are the latest samples from Built lines.
Unsampled nodes contribute zero. Only elapsedMs measures actual wall time.
The report is diagnostic only. Lake always decides what actually rebuilds.
"""
import argparse
from contextlib import contextmanager
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
import tomllib

import market_fee
import market_replay as replay
import pool_workspace as ws


DEFAULT = (replay.MODULE, replay.ROUTER, replay.BOOT, *replay.REPLAY_MODULES)
MODULE = r"FormalEVM(?:\.\w+)+"
IMPORT = re.compile(rf"^\s*(?:public\s+)?import\s+({MODULE})\b", re.M)
BUILT = re.compile(rf"\[\s*\d+/\d+\] Built ({MODULE}) \(([0-9]+(?:\.[0-9]+)?)(ms|s)\)\s*$", re.M)


def dependencies(targets):
    graph = {}
    todo = list(targets)
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        if not re.fullmatch(MODULE, name):
            raise ValueError(f"Invalid target {name}")
        path = ws.ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        graph[name] = set(IMPORT.findall(path.read_text()))
        todo.extend(graph[name])
    return graph


def consumers(source):
    cfg = tomllib.loads((ws.ROOT / "lakefile.toml").read_text())
    inputs = {x["name"] for x in cfg["input_file"] if Path(x["path"]) == source}
    names = {root for lib in cfg["lean_lib"] if inputs.intersection(lib.get("needs", ()))
             for root in lib["roots"]}
    if not names:
        raise ValueError(f"No local Lake targets declared for {source}")
    return names


def timings(log):
    # Do not count replayed jobs, build diagnostics or native compiler facets.
    plain = re.sub(r"\x1b\[[0-9;]*m", "", log)
    return {name: round(float(t) * (1000 if unit == "s" else 1))
            for name, t, unit in BUILT.findall(plain)}


def impact(graph, changes, measured, limit):
    # Follow all paths from every changed input. A module k dominates n
    # only if every such path to n passes through k. This avoids counting
    # a downstream consumer twice at a fork/join in the proof graph.
    dominates, longest = {}, {}
    for n in TopologicalSorter(graph).static_order():
        affected = graph[n] & dominates.keys()
        if n in changes:
            dominates[n] = {n}
        elif affected:
            dominates[n] = {n} | set.intersection(*(dominates[d] for d in affected))
        else:
            continue
        duration, path = max((longest[d] for d in affected), default=(0, []))
        longest[n] = duration + measured.get(n, 0), [*path, n]

    samples = measured.keys() & dominates.keys()
    chain, path = max(longest.values(), default=(0, []))

    def hot(n):
        downstream = [k for k in dominates if n in dominates[k]]
        return dict(module=n, ms=measured[n], via=sorted(graph[n] & dominates.keys()),
                    dominates=len(downstream), dominatedMs=sum(measured.get(k, 0) for k in downstream))

    return dict(modules=len(graph), affected=len(dominates), roots=sorted(changes & graph.keys()),
                sampled=len(samples), moduleMs=sum(measured[n] for n in samples),
                criticalMs=chain, criticalPath=path if chain else [],
                slowest=[hot(n) for n in sorted(samples, key=lambda x: (-measured[x], x))[:limit]],
                othersBuilt=sorted(measured.keys() - samples))


@contextmanager
def repriced(targets, wanted):
    """Require a warm baseline, then apply the CLI's fee specialization privately."""
    template = ws.ROOT / market_fee.TEMPLATE.parent
    _, local = market_fee.operands(market_fee.market.read(template, market_fee.market.SOURCES))
    if not 256 <= wanted[0] < wanted[1] <= 65535 or wanted == local:
        raise ValueError("Provide a different valid fee")
    work = ws.ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        ws._sources(root, market=True)
        ws._seed(root)
        cmd = ["build", *targets]
        subprocess.run(["lake", "--no-build", *cmd], cwd=root, check=True, stdout=subprocess.DEVNULL)
        market_fee.configure(root, wanted, local)
        yield root


def rebuild(root, targets):
    start = monotonic()
    run = subprocess.run(["lake", "build", *targets], cwd=root, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    if run.returncode:
        raise RuntimeError(run.stdout)
    return timings(run.stdout), round(1000 * (monotonic() - start))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", nargs="?", type=Path, help="Lake log for the same source revision")
    parser.add_argument("--input", type=Path, default=market_fee.TEMPLATE, help="Lake input path from project root")
    parser.add_argument("--target", action="append", help="Lean module under FormalEVM (repeatable)")
    parser.add_argument("--measure", type=int, nargs=2, metavar=("NET", "SCALE"))
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    targets = tuple("FormalEVM." + x.removeprefix("FormalEVM.") for x in args.target or DEFAULT)
    graph, roots = dependencies(targets), consumers(args.input)
    if args.measure:
        if args.log or args.input != market_fee.TEMPLATE:
            parser.error("--measure specializes Exchange.fem and needs no log")
        with repriced(targets, tuple(args.measure)) as root:
            measured, elapsed = rebuild(root, targets)
    else:
        measured, elapsed = timings(args.log.read_text()) if args.log else {}, None
    report = impact(graph, roots, measured, args.limit)
    # Only elapsedMs is wall time. Dependency chains skip unsampled durations.
    print(json.dumps(dict(input=str(args.input), targets=targets, elapsedMs=elapsed, **report), indent=2))


if __name__ == "__main__":
    main()
