"""Prove the smallest contracts that show one step of the Core engine.

    python3 -B untrusted/core_small.py           sources marked VERIFIED must verify
    python3 -B untrusted/core_small.py --open    try the others and name those that verify now

The first line of each source in tests/core/small says which of the two it is. A source that
does not say it is named and makes the run fail, after the others have been tried.
An OPEN source is correct, but the engine rejects its package or gives no answer.
A contract that creates another one or replaces it imports its source, and the package of that one comes first.
"""
import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

from core_suite import BOUND, DRIVER, ROOT, Failure, outcome

MARKS = "// VERIFIED", "// OPEN"


def children(source):
    """The imported sources of the contracts that this one creates or replaces."""
    text = source.read_text()
    found = [source.parent / name for name in re.findall(r'^import "(.+)"', text, re.M)]
    return [path for path in found if re.search(rf"\b(create|upgrade from) {path.stem}\b", text)]


def build(source, folder, seconds):
    """Build one package, after those that it needs. The packages, or a rejection."""
    linked = {}
    for path in children(source):
        rows, data = build(path, folder, seconds)
        if data["status"] != "verified":
            return linked, data
        linked |= rows
    flags = [x for path, package in linked.items() for x in ("--callee", path, package)]
    package = folder / source.stem
    run = subprocess.run([*BOUND, *DRIVER, "build", source, package, *flags], cwd=ROOT,
                         capture_output=True, text=True, timeout=seconds)
    return linked | {source: package}, outcome("build", run.returncode, run.stdout)


def sources():
    """The small sources that must verify, those that are open and those that do not say."""
    paths = sorted((ROOT / "tests/core/small").glob("*.hence"))
    marks = [path.read_text().split("\n", 1)[0] for path in paths]
    return [[p for p, m in zip(paths, marks) if m == mark] for mark in MARKS] + [[p for p, m in zip(paths, marks) if m not in MARKS]]


def attempt(source, seconds):
    """What the driver says about one source, and why it rejects it."""
    with TemporaryDirectory(dir=ROOT / ".work", prefix="small-") as tmp:
        try:
            _, data = build(source, Path(tmp), seconds)
        except subprocess.TimeoutExpired:
            return False, f"no answer in {seconds} seconds"
        except Failure as exc:
            return False, str(exc)
    row = next(iter(data.get("open", ())), {})
    return data["status"] == "verified", f"{data.get('reason')} in {row.get('method')}: {row.get('goal')}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--open", action="store_true", help="try the sources that are still open")
    parser.add_argument("--seconds", type=int, default=300, help="limit for each source")
    args = parser.parse_args()
    (ROOT / ".work").mkdir(exist_ok=True)
    failed = []
    closed, still, unmarked = sources()
    for source in unmarked:
        print(f"{source.stem}  not tried, the first line is none of {', '.join(MARKS)}", flush=True)
    for source in still if args.open else closed:
        start = time.monotonic()
        verified, why = attempt(source, args.seconds)
        note = ("verified, now mark it so" if args.open else "verified") if verified else why
        print(f"{source.stem}  {time.monotonic() - start:.0f} s  {note}", flush=True)
        if not verified and not args.open:
            failed.append(source.stem)
    said = [f"{word}: {', '.join(names)}" for word, names in (("no longer verified", failed), ("unmarked", [p.stem for p in unmarked])) if names]
    raise SystemExit("\n".join(said) or 0)


if __name__ == "__main__":
    main()
