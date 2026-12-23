"""A limit of the block time is part of the theorem, and the report says so for every package in it.

    python3 -B scripts/test_core_clock.py

The driver gives all packages of a certificate the same limits. The report does not rely on that: it reads
them from the theorem. Here one package gets a limit of the time and another one a smaller block, and the
report has to state the lowest limit of the time and the largest block.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts")]
import core
from core_suite import DRIVER, FAST, accept, need, reject

SMALL = ROOT / "tests/core/small"
LESS = core.BLOCK - 1000
RECORD = "def package : Package := "
# The theorem about two versions takes the limit of the first one as a premise of every step.
STATED = """
example : ¬ verified.contract.Ticks (2^64) := fun h => absurd (h.1 64 rfl) (by decide)
example (init : EVM.Bytes) (need : Nat) (h : Succession.Guarantee verified.contract init need) :
    verified.contract.base.whole.Pledge init need verified.contract.course .first verified.contract.Keeps verified.contract.Ticks := h.lives
end Certificate
"""


def altered(text, second):
    """The text of a certificate in which the other package has a clock, and the main one a smaller block. The
    second version comes before the first one, and a contract after those that it creates."""
    head, *packages = text.split(RECORD)
    need(len(packages) == 2, "expected two packages")
    main, other = (0, 1) if second else (1, 0)
    for i, old, new in (other, "clock := none", "clock := some 64"), (main, f"block := {core.BLOCK}", f"block := {LESS}"):
        need(old in packages[i], f"no {old} in a package")
        packages[i] = packages[i].replace(old, new, 1)
    text = RECORD.join([head, *packages])
    return text.replace("\nend Certificate\n", STATED) if second else text


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    core.tactics("compiled")
    clock = "--clock", 64
    with TemporaryDirectory(dir=ROOT / ".work", prefix="clock-") as tmp:
        tmp = Path(tmp)
        old, new = SMALL / "Term.hence", SMALL / "TermV2.hence"
        said = accept(DRIVER, "build", old, tmp / "Term", *clock), accept(DRIVER, "build", new, tmp / "TermV2", *clock, "--callee", old, tmp / "Term")
        need([x["clock"] for x in said] == [64, 64], "the report does not state the limit of the time")
        # The same packages without the limit.
        reject(DRIVER, "the first version for every time", "verify", old, tmp / "Term", *FAST, reasons={"condition"}, methods=["extend()"])
        reject(DRIVER, "the second version for every time", "verify", new, tmp / "TermV2", *FAST, "--callee", old, tmp / "Term",
               reasons={"condition", "callee"}, methods=["extend()"])
        for name, other in ("DeskV2", "Desk"), ("Maker", "Box"):
            accept(DRIVER, "build", SMALL / f"{other}.hence", tmp / other)
            accept(DRIVER, "build", SMALL / f"{name}.hence", tmp / name, "--callee", SMALL / f"{other}.hence", tmp / other)
            parts = [core.member(SMALL / f"{x}.hence", tmp / x) for x in (name, other)]
            write = core.certificate
            with patch.object(core, "certificate", lambda *args: altered(write(*args), parts[0].replaces)):
                found = core.check(parts[0], parts[1:], core.BLOCK, False)
            need((found["clock"], found["blockGasLimit"]) == (64, core.BLOCK),
                 f"the report of {name} states clock {found['clock']} and block {found['blockGasLimit']}, but {other} has 64 and {core.BLOCK}")
    print("clock: two versions verify with it and not without it, two reports state the limits of the other package")


if __name__ == "__main__":
    main()
