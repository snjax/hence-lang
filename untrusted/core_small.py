"""Prove the smallest contracts that show one step of the Core engine.

    python3 -B untrusted/core_small.py           sources marked VERIFIED must verify
    python3 -B untrusted/core_small.py --open    try the others and name those that verify now

The first line of each source in tests/core/small says which of the two it is.
An OPEN source is correct, but the engine rejects its package or gives no answer.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from core_suite import BOUND, DRIVER, ROOT, Failure, outcome

MARKS = "// VERIFIED", "// OPEN"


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
    failed, sources = [], sorted((ROOT / "tests/core/small").glob("*.hence"))
    for source in sources:
        mark = source.read_text().split("\n", 1)[0]
        if mark not in MARKS:
            raise SystemExit(f"{source}: the first line has to be one of {', '.join(MARKS)}")
        if (mark == MARKS[1]) != args.open:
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
