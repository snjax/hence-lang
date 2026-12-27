"""Prove the smallest contracts that show one step of the Core engine.

    python3 -B untrusted/core_small.py           sources marked VERIFIED must verify, REFUSED ones must not
    python3 -B untrusted/core_small.py --open    try the others and name those that verify now
    python3 -B untrusted/core_small.py --folder tests/core/formulas   what most contracts compute: fees, shares, interest
    python3 -B untrusted/core_small.py --part K/N   every N-th source, from the K-th on. All parts together have every source
    python3 -B untrusted/core_small.py --write   store the reasons to revert that the reports list, after a look at the difference

The first line of each source in tests/core/small says what it is. A source that does not say it
is named and makes the run fail, after the others have been tried.
An OPEN source is correct, but the engine rejects its package or gives no answer.
A REFUSED source is wrong or too much for the engine, which has to reject it for the reason in that line.
The report of a VERIFIED source has to show a successful call of every method, except for those that
the line names: "// VERIFIED without a successful reset()".
It may list only the reasons to revert that tests/core/listed.json has for the source. One more means that the proof which
excluded it got lost, and the run fails. One less is reported: either a new proof excludes it, or the report hides it.
For a source with calls in tests/core/reasons.json those decide, see core_reasons.py.
Any of the three may add options of the driver: "// VERIFIED with --clock 64". The imports get them too.
With "// VERIFIED, with fields in a shared slot" the package has to have such a slot. The driver proves a source whose proof stays
open there with a slot for each field, and without these words nobody would hear of it.
A contract that creates another one or replaces it imports its source, and the package of that one comes first.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import os
import re
import subprocess
from tempfile import TemporaryDirectory
import time

import core_reasons
from core_suite import BOUND, DRIVER, ROOT, Failure, core_solvers, outcome, uncalled

MARKS = r"// (VERIFIED|OPEN|REFUSED ([a-z-]+))(?: with (--[a-z-]+ \w+))?(?: without a successful (.+?))?(, with fields in a shared slot)?(?=\n|$)"

# The reasons to revert in the reports of this run, for the sources without stored calls.
listed = {}


def children(source):
    """The imported sources of the contracts that this one creates or replaces."""
    text = source.read_text()
    found = [source.parent / name for name in re.findall(r'^import "(.+)"', text, re.M)]
    return [path for path in found if re.search(rf"\b(create|upgrade from) {path.stem}\b", text)]


def build(source, folder, seconds, options=(), needs=children):
    """Build one package, after those that it NEEDS. The packages, or a rejection."""
    linked = {}
    for path in needs(source):
        rows, data = build(path, folder, seconds, options, needs)
        if data["status"] != "verified":
            return linked, data
        linked |= rows
    flags = [x for path, package in linked.items() for x in ("--callee", path, package)]
    package = folder / source.stem
    with subprocess.Popen([*BOUND, *DRIVER, "build", source, package, *flags, *options], cwd=ROOT,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as run:
        try:
            out, _ = run.communicate(timeout=seconds)
        except subprocess.TimeoutExpired:
            run.terminate()     # then the driver says what it was busy with
            raise subprocess.TimeoutExpired(run.args, seconds, stderr=run.communicate()[1]) from None
    return linked | {source: package}, outcome("build", run.returncode, out)


def late(exc):
    """What the driver said when the time was over."""
    return f"no answer in {exc.timeout} seconds, {exc.stderr.strip().splitlines()[-1].strip()}"


def sources(folder=None):
    """The mark of every small source, and the reason for which it has to be rejected. A source that
    does not say what it is has no mark."""
    found = {}
    for path in sorted((folder or ROOT / "tests/core/small").glob("*.hence")):
        mark = re.fullmatch(MARKS, path.read_text().split("\n", 1)[0])
        found[path] = (mark[1].split()[0], mark[2]) if mark else (None, None)
    return found


def attempt(source, seconds):
    """What the driver says about one source: whether it verifies as its first line says, the reason if not, and a text about it."""
    mark = re.match(MARKS, source.read_text())
    options = mark[3].split() if mark and mark[3] else ()
    with TemporaryDirectory(dir=ROOT / ".work", prefix="small-") as tmp:
        try:
            _, data = build(source, Path(tmp), seconds, options)
        except subprocess.TimeoutExpired as exc:
            return False, None, late(exc)
        except Failure as exc:
            return False, None, str(exc)
    if data["status"] == "verified":
        if mark and mark[5] and not data["storage"].get("shared"):
            return False, None, "verified, but every field has a slot of its own"
        if core_reasons.named(source) not in core_reasons.stored():
            listed[core_reasons.named(source)] = sorted(core_reasons.undecided(data))
        elif fault := core_reasons.compare(source, data):
            return False, None, fault
        shown = uncalled(data)
        expected = mark[4].split(", ") if mark and mark[4] else []
        return shown == expected, None, f"no successful call of {', '.join(shown) or 'any other method'}, expected of {', '.join(expected) or 'none'}"
    row = next(iter(data.get("open", ())), {})
    return False, data.get("reason"), f"{data.get('reason')} in {row.get('method')}: {row.get('goal')}"


def unexpected(name, known):
    """What is wrong with the reasons that this report lists, and what is only new about them."""
    if name not in listed or name in known and listed[name] == known[name]:
        return None, None
    if name not in known and not name.startswith("tests/core/"):
        return None, None   # a source of somebody who tries something
    if name not in known:
        return "its reasons to revert are not stored yet, look at them and run again with --write", None
    more, less = (sorted({*a} - {*b}) for a, b in ((listed[name], known[name]), (known[name], listed[name])))
    return (f"these reasons to revert were excluded before, so a proof got lost: {more}" if more else None,
            f"these reasons are not listed any more, store that with --write if they cannot occur: {less}" if less else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--open", action="store_true", help="try the sources that are still open")
    parser.add_argument("--folder", type=Path, help="where the sources are, tests/core/small unless given")
    parser.add_argument("--seconds", type=int, default=300, help="limit for each source")
    parser.add_argument("--jobs", type=int, default=1, help="sources at the same time, which share the threads of Lean")
    parser.add_argument("--part", default="1/1", metavar="K/N", help="only every N-th source, from the K-th on")
    parser.add_argument("--write", action="store_true", help="store which reasons to revert the reports list")
    args = parser.parse_args()
    part = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", args.part)
    if not part or int(part[1]) > int(part[2]):
        parser.error("--part needs K/N with K from 1 to N")
    k, n = map(int, part.groups())
    store = ROOT / "tests/core/listed.json"
    known = json.loads(store.read_text()) if store.exists() else {}
    if args.jobs > 1:
        threads = int(os.environ.get("LEAN_NUM_THREADS") or os.cpu_count())
        os.environ["LEAN_NUM_THREADS"] = str(max(2, threads // args.jobs))
    core_solvers.find()
    (ROOT / ".work").mkdir(exist_ok=True)
    failed = []
    found = dict(list(sources(args.folder and args.folder.resolve()).items())[k - 1::n])
    if not found:
        parser.error(f"no source in {args.folder or 'tests/core/small'} for part {args.part}")
    unmarked = [source.stem for source, (mark, _) in found.items() if not mark]
    for name in unmarked:
        print(f"{name}  not tried, the first line has to be // VERIFIED, // OPEN or // REFUSED reason", flush=True)
    todo = [(source, mark, expected) for source, (mark, expected) in found.items() if mark and (mark == "OPEN") == args.open]

    def one(source):
        start = time.monotonic()
        return *attempt(source, args.seconds), time.monotonic() - start

    with ThreadPoolExecutor(args.jobs) as pool:
        runs = {pool.submit(one, source): (source, mark, expected) for source, mark, expected in todo}
        for run in as_completed(runs):
            source, mark, expected = runs[run]
            verified, reason, why, took = run.result()
            note = ("verified, now mark it so" if args.open else "verified") if verified else why
            print(f"{source.stem}  {took:.0f} s  {note}", flush=True)
            good = not verified and reason == expected if mark == "REFUSED" else verified
            if not good and not args.open:
                failed.append(f"{source.stem} is {'verified' if verified else 'not verified'}, but marked {mark}")
            if verified and mark == "VERIFIED" and not args.write:
                lost, new = unexpected(core_reasons.named(source), known)
                if lost:
                    failed.append(f"{source.stem}: {lost}")
                if new:
                    print(f"{source.stem}  {new}", flush=True)
    if unmarked:
        failed.append(f"unmarked: {', '.join(unmarked)}")
    gone = sorted(name for name in known if not (ROOT / name).is_file())
    if args.write:
        rows = {k: v for k, v in (known | listed).items() if k not in gone}
        store.write_text("{\n" + ",\n".join(f"{json.dumps(k)}: {json.dumps(v)}" for k, v in sorted(rows.items())) + "\n}\n")
    elif gone:
        failed.append(f"reasons are stored for sources that are gone, run again with --write: {', '.join(gone)}")
    raise SystemExit("\n".join(failed) or 0)


if __name__ == "__main__":
    main()
