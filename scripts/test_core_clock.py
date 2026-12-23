#!/usr/bin/env python3
"""A limit on block times: it is a condition of the theorem, and a proof that needs it fails without it.

    python3 -B scripts/test_core_clock.py

tests/core/small/Deadline.hence stores `now + 60 days`. Near 2^256 this needs more than one word, and the
specification lists no reason to fail there.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import BEHAVIOR, DRIVER, accept, need, reject

SOURCE = ROOT / "tests/core/small/Deadline.hence"


def main():
    with TemporaryDirectory(dir=ROOT / ".work", prefix="clock-") as tmp:
        package = Path(tmp) / "package"
        for action in "build", "verify":
            report = accept(DRIVER, action, SOURCE, package, "--clock", "64")
            need(report["clock"] == 64, f"{action}: the report does not state the limit")
        reject(DRIVER, "no limit on block times", "verify", SOURCE, package, reasons=BEHAVIOR, methods=["extend()"])
    print("clock: verified below 2^64, rejected without a limit")


if __name__ == "__main__":
    main()
