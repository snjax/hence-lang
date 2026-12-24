"""Compare what the Core engine does with the contracts in tests/core/unseen with what it did before.

    python3 -B untrusted/core_unseen.py [--jobs J] [--part K/N] [--seconds S] [--write [FILE]] [SOURCE ...]

`results.json` in that folder has one entry for each source: "verified", "open" if the engine rejects its
package or gives no answer in time, or "refused" with the reason if the compiler or the reader does not
take it. The run fails if a source does something else, better or worse, or has no entry. Then look at it
and store the new result with --write. "methods" lists what is open or has no successful call in the report.
A change there is only printed, because it depends on the time that a run has. "options" are options of `hence build`
that a user would give for this contract, such as a limit for block times.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from core_small import build, late
from core_suite import ROOT, Failure, core_solvers, uncalled

FOLDER = ROOT / "tests/core/unseen"
STORE = FOLDER / "results.json"
PROOF = "condition", "layout"  # In such a case the code may be right, but there is no proof.


def result(source, seconds, options=()):
    """The entry of one source and a line about the first open condition."""
    with TemporaryDirectory(dir=ROOT / ".work", prefix="unseen-") as tmp:
        try:
            _, data = build(source, Path(tmp), seconds, options)
        except subprocess.TimeoutExpired as exc:
            return {"result": "open"}, late(exc)
        except Failure as exc:
            return {"result": "failed"}, str(exc)
    if data["status"] == "verified":
        missing = uncalled(data)
        return {"result": "verified"} | ({"methods": missing} if missing else {}), f"gas {data['constructor']['gas']} and up to {max((m['gas'] for m in data['methods']), default=0)}"
    rows = data.get("open") or [{}]
    text = ": ".join(filter(None, [rows[0].get("method"), str(rows[0].get("goal")).splitlines()[0]]))
    if data["reason"] not in PROOF:
        return {"result": "refused", "reason": data["reason"]}, text
    return {"result": "open", "methods": sorted({str(row.get("method")) for row in rows})}, text


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("sources", nargs="*", type=Path, metavar="SOURCE")
    parser.add_argument("--jobs", type=int, default=1, help="sources at the same time, which share the threads of Lean")
    parser.add_argument("--part", default="1/1", metavar="K/N", help="only every N-th source")
    parser.add_argument("--seconds", type=int, default=600, help="limit for each source")
    parser.add_argument("--write", nargs="?", const=STORE, type=Path, metavar="FILE", help="store the results")
    args = parser.parse_args()
    if args.jobs > 1:
        threads = int(os.environ.get("LEAN_NUM_THREADS") or os.cpu_count())
        os.environ["LEAN_NUM_THREADS"] = str(max(2, threads // args.jobs))
    core_solvers.find()
    (ROOT / ".work").mkdir(exist_ok=True)
    k, n = map(int, args.part.split("/"))
    known = json.loads(STORE.read_text()) if STORE.exists() else {}
    every = {str(path.relative_to(FOLDER)): path for path in sorted(FOLDER.rglob("*.hence"))}
    todo = [str(path.resolve().relative_to(FOLDER)) for path in args.sources] or list(every)[k - 1::n]
    failed = [] if args.sources else [f"{name} has an entry and no source" for name in known if name not in every]

    def one(name):
        start = time.monotonic()
        options = known.get(name, {}).get("options", [])
        entry, text = result(every[name], args.seconds, options)
        entry |= {"options": options} if options else {}
        return name, entry, text, time.monotonic() - start

    with ThreadPoolExecutor(args.jobs) as pool:
        for name, entry, text, took in pool.map(one, todo):
            print(f"{name}  {took:.0f} s  {entry['result']}, {text}", flush=True)
            old = known.get(name)
            if entry != old:
                print(f"  stored: {json.dumps(old)}\n  now:    {json.dumps(entry)}", flush=True)
            if not old or any(entry.get(x) != old.get(x) for x in ("result", "reason")):
                failed.append(f"{name} was {old and old['result']} and is {entry['result']} now")
            known[name] = entry
    if args.write:
        args.write.write_text(json.dumps(dict(sorted(known.items())), indent=1) + "\n")
        return 0
    print("\n".join(failed) or f"{len(todo)} sources as stored")
    return bool(failed)


if __name__ == "__main__":
    raise SystemExit(main())
