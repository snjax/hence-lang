"""Compare the work for some paths of the Core engine with what it was when it was stored.

    python3 -B untrusted/core_costs.py [--jobs J] [--long] [--write] [--made NAME=FILE] [SOURCE ...]
    python3 -B untrusted/core_costs.py --all SOURCE       every path of these sources, to choose from

A change of the engine can make a path many times dearer, and it is still proved, so no other check notices it.
`costs.json` in tests/core has a few paths for each source with their heartbeats, in thousands. They do not depend on
the machine. The run names each path whose work differs by more than a fifth, and fails if one takes more than
twice as much, is open or does not exist any more. Then look for the reason, or store the new numbers with --write.
A source has a hash of its code: if the compiler makes other code now, the numbers may differ for this reason.
"callees" are the sources whose packages it needs, in their order, "clock" is the limit for block times, and "apart": true
gives each field a storage slot of its own.
To add a path, write its number, such as "3.4": 0, and run with --write.
The paths under "long" take minutes and are only run with --long.

To compile ThreePool takes most of the time. With --made ThreePool=FILE its certificate file is taken from there.
Whoever keeps such a file has to make it again when the hints change.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
import core_solvers

STORE = ROOT / "tests/core/costs.json"
NOTED, MOST = 1.2, 2


class Made(Exception):
    """Ends the driver before it asks Lean, with the text of the certificate and the code."""


def certificate(source, package, callees=(), clock=None, apart=False):
    """The certificate file of a source and its code. The package, which nobody has checked, is left in its folder."""
    def stop(main, others, limit, first, clock=None, *rest, **options):
        made, = package.parent.glob(f".{package.name}-*/package")
        shutil.copytree(made, package)
        # The other packages are left out: only the paths of this contract count.
        raise Made(core.certificate(main, others, limit, False, clock, True, None, False), main.runtime)
    check, core.check = core.check, stop
    try:
        core.build(source, package, core.BLOCK, callees, clock=clock, apart=apart)
    except Made as made:
        return made.args
    finally:
        core.check = check
    raise AssertionError(f"{source} came to no certificate")


def costs(name, entry, everything=False, made=None):
    """The hash of the code, which a file that was `made` before does not say, and for each path whether it is proved and its heartbeats."""
    core.tactics("compiled")
    if not core.compiled:
        raise SystemExit("There is no library of the tactics for this engine: python3 -B scripts/core_native.py")
    with TemporaryDirectory(prefix="costs-") as tmp:
        folder, callees = Path(tmp), []
        for other in () if made else entry.get("callees", ()):
            certificate(ROOT / other, folder / Path(other).stem)
            callees.append((ROOT / other, folder / Path(other).stem))
        text, code = (Path(made).read_text(), None) if made else certificate(ROOT / name, folder / "main", callees, entry.get("clock"), entry.get("apart", False))
        file, log = folder / "Certificate.lean", folder / "progress"
        file.write_text(text)
        only = [] if everything else ["-Dweak.hence.core.only=" + "|".join(path.split("/")[0] + " " for path in (*entry["paths"], *entry.get("long", ())))]
        # Each path proves its own loops: which one of them comes first does not matter then.
        out, err, _ = core.lean(f"-Dweak.hence.core.progress={log}", "-Dweak.hence.core.shared=false", *only, "--json", file)
        found, label = {}, ""
        # Paths that are proved at the same time mix their lines, but each result follows its own name.
        for line in log.read_text().splitlines() if log.exists() else ():
            if row := re.fullmatch(r"  (proved|open) after \d+ ms, (\d+) beats", line):
                found[label] = row[1], int(row[2])
            elif not line.startswith(" "):
                label = re.sub(r" at pc \d+$", "", line)
        if not found:
            errors = [row["data"] for row in map(json.loads, out.splitlines()) if row["severity"] == "error"]
            print(f"{name}: no path was tried\n" + "\n".join([*errors, err])[:1000], flush=True)
        return code and hashlib.sha256(code).hexdigest()[:16], found


def one(job):
    name, entry, everything, made = job
    start = time.monotonic()
    return name, *costs(name, entry, everything, made), time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("sources", nargs="*", metavar="SOURCE", help="as in costs.json, from the root of the repository")
    parser.add_argument("--jobs", type=int, default=1, help="sources at the same time, which share the threads of Lean")
    parser.add_argument("--long", action="store_true", help="also the paths that take minutes")
    parser.add_argument("--write", action="store_true", help="store the numbers")
    parser.add_argument("--all", action="store_true", help="print the numbers of every path and compare nothing")
    parser.add_argument("--made", action="append", default=[], metavar="NAME=FILE", help="a certificate file that is there already")
    args = parser.parse_args()
    if args.jobs > 1:
        threads = int(os.environ.get("LEAN_NUM_THREADS") or os.cpu_count())
        os.environ["LEAN_NUM_THREADS"] = str(max(2, threads // args.jobs))
    core_solvers.find()
    known = json.loads(STORE.read_text()) if STORE.exists() else {}
    names = args.sources or list(known)
    made = dict(row.split("=", 1) for row in args.made)
    failed = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for name, code, found, took in pool.map(one, [(name, known.get(name, {}) if args.long else {**known.get(name, {}), "long": {}}, args.all, made.get(Path(name).stem)) for name in names]):
            print(f"{name}  {took:.0f} s", flush=True)
            if args.all:
                print(*(f"  {beats:8} {path}{'' if state == 'proved' else ' OPEN'}" for path, (state, beats) in found.items()), sep="\n", flush=True)
                continue
            entry = known[name]
            if code and entry.get("code") not in (None, code):
                print("  the compiler makes other code than when the numbers were stored")
            groups = [entry["paths"], entry["long"]] if args.long and "long" in entry else [entry["paths"]]
            for group, path, old in [(group, *row) for group in groups for row in group.items()]:
                if not old:
                    del group[path]
                    path = next((full for full in found if full.split("/")[0] == path), path)
                state, now = found.get(path, ("not there", 0))
                if state != "proved":
                    print(f"  {path}: {state}")
                    failed.append(f"{name}, {path}: {state}")
                    continue
                if old and not 1 / NOTED <= now / old <= NOTED:
                    print(f"  {path}: {old} before, {now} now, {now / old:.2f} times")
                if old and now > MOST * old:
                    failed.append(f"{name}, {path}: {now / old:.1f} times the work")
                group[path] = now
            entry["code"] = code or entry.get("code")
    if args.all:
        return 0
    if args.write:
        STORE.write_text(json.dumps(known, indent=1) + "\n")
    print("\n".join(failed) or "no path takes more than twice the work")
    return bool(failed) and not args.write


if __name__ == "__main__":
    raise SystemExit(main())
