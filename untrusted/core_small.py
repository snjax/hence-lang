"""Prove the smallest contracts that show one step of the Core engine.

    python3 -B untrusted/core_small.py           sources marked VERIFIED must verify
    python3 -B untrusted/core_small.py --open    try the others and name those that verify now

The first line of each source in tests/core/small says which of the two it is. A source that
does not say it is named and makes the run fail, after the others have been tried.
An OPEN source is correct, but the engine rejects its package or gives no answer.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from core_suite import BOUND, DRIVER, ROOT, Failure, outcome

MARKS = "// VERIFIED", "// OPEN"


def sources():
    """The small sources that must verify, those that are open and those that do not say."""
    paths = sorted((ROOT / "tests/core/small").glob("*.hence"))
    marks = [path.read_text().split("\n", 1)[0] for path in paths]
    return [[p for p, m in zip(paths, marks) if m == mark] for mark in MARKS] + [[p for p, m in zip(paths, marks) if m not in MARKS]]


def attempt(source, seconds):
    """What the driver says about one source, and why it rejects it."""
    with TemporaryDirectory(dir=ROOT / ".work", prefix="small-") as tmp:
        try:
            run = subprocess.run([*BOUND, *DRIVER, "build", source, Path(tmp) / "package"], cwd=ROOT,
                                 capture_output=True, text=True, timeout=seconds)
            data = outcome("build", run.returncode, run.stdout)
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
