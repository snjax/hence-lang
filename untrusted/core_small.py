"""Prove the smallest contracts that show one step of the Core engine.

    python3 -B untrusted/core_small.py           sources marked VERIFIED must verify
    python3 -B untrusted/core_small.py --open    try the others and name those that verify now

The first line of each source in tests/core/small says which of the two it is.
An OPEN source is correct, but the engine rejects its package or gives no answer.
A contract that creates another one imports its source, and the package of that one comes first.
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
    """The imported sources of the contracts that this one creates."""
    text = source.read_text()
    found = [source.parent / name for name in re.findall(r'^import "(.+)"', text, re.M)]
    return [path for path in found if re.search(rf"\bcreate {path.stem}\b", text)]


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
    """Every small source and whether it is still open."""
    marks = {path: path.read_text().split("\n", 1)[0] for path in sorted((ROOT / "tests/core/small").glob("*.hence"))}
    for path, mark in marks.items():
        if mark not in MARKS:
            raise SystemExit(f"{path}: the first line has to be one of {', '.join(MARKS)}")
    return {path: mark == MARKS[1] for path, mark in marks.items()}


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
    for source, still in sources().items():
        if still != args.open:
            continue
        start = time.monotonic()
        verified, why = attempt(source, args.seconds)
        note = ("verified, now mark it so" if args.open else "verified") if verified else why
        print(f"{source.stem}  {time.monotonic() - start:.0f} s  {note}", flush=True)
        if not verified and not args.open:
            failed.append(source.stem)
    raise SystemExit(f"no longer verified: {', '.join(failed)}" if failed else 0)


if __name__ == "__main__":
    main()
