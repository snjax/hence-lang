"""Conditions with a name, and quotients of two words: packages that verify, and altered ones that must not.

    python3 -B scripts/test_core_names.py

tests/core/small/Trio.hence tests all arguments of its constructor at once, and the prover looks behind the name of
this long condition. It must find only what the code tests there.

tests/core/small/Accrual.hence divides a product of two words by 10^18 and joins the parts of the quotient.

tests/core/small/Drawings.hence takes a part of a sum that can be longer than a word, so the quotient can be too.

tests/core/small/Accrued.hence rounds up what a share has earned since a moment. The least number is found without a loop.

tests/core/small/Covered.hence multiplies two numbers that both can be longer than a word, and compares three words.

tests/core/small/ShareOrNone.hence limits a number that depends on a condition, and only one arm tests the limit.
In tests/core/small/ClockedShare.hence the time stands in what holds after a branch.

tests/core/small/TakeOut.hence asks for the most that can go out and the least that has to, so the unknown is subtracted.
tests/core/small/TwoLimits.hence has several limits for one number, and each of them can be absent.
"""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import DRIVER, FAST, accept, need, parallel, read_hex, reject, write_image

SMALL = ROOT / "tests/core/small"
SOURCES = TRIO, ACCRUAL, DRAWINGS, ACCRUED, COVERED, ONE_ARM, CLOCKED, TAKE_OUT, LIMITS = [SMALL / f"{name}.hence" for name in (
    "Trio", "Accrual", "Drawings", "Accrued", "Covered", "ShareOrNone", "ClockedShare", "TakeOut", "TwoLimits")]
CONTROLS = {
    # PUSH2 0x140, MLOAD, PUSH1 160, SHR: PUSH1 255 leaves only the highest bit of the third account in the test.
    "an account that is no address": (TRIO, "creation", "61014051" "60a01c", "61014051" "60ff1c", "constructor", {"layout", "unsupported", "condition"}),
    # PUSH1 238, SHL joins the upper part of the quotient by 10^18. One bit less is a wrong quotient if it is not empty.
    "the upper part of the quotient a bit too low": (ACCRUAL, "runtime", "60121c", "60131c", "earnedBy(address)", {"condition"}),
    # DUP2, LT, DUP7, MUL multiplies the carry of the sum by the weight. EQ loses the carry.
    "the carry of a sum that is lost": (DRAWINGS, "runtime", "81108602", "81148602", "releasable(address)", {"condition"}),
    # PUSH1 1, DUP2, ADD rounds up. With PUSH1 2 the number is large enough, but not the least one.
    "a number that is not the least one": (ACCRUED, "runtime", "60018101", "60028101", "debtOf(uint256)", {"condition"}),
    # DUP5, DUP2, LT, SWAP1, DUP4, ADD takes the carry of the middle words into the third one. EQ loses it.
    "the carry into the third word that is lost": (COVERED, "runtime", "848110908301", "848114908301", "check(uint256,uint256,uint256,uint256)", {"condition"}),
    # PUSH1 1, PUSH1 192, SHL, LT: the limit in the arm that has to test it. With PUSH1 193 it is twice as high.
    "a limit that is too high in one arm": (ONE_ARM, "runtime", "600160c01b10909117", "600160c11b10909117", "join(uint256,uint256,uint256)", {"condition"}),
    # TIMESTAMP, LT, PUSH1, JUMPI chooses the earlier one of the time and the end, which stands in the code. GT takes the later one.
    "the later one of two times": (CLOCKED, "runtime", "4210606f57", "4211606f57", "update()", {"condition"}),
    # DIV, PUSH1 1, ADD rounds up what has to be sold. With PUSH1 2 it is enough, but not the least.
    "one more than has to be sold": (TAKE_OUT, "runtime", "0460010160", "0460020160", "least(uint256,uint256,uint256)", {"condition"}),
    # DIV, DUP2, DUP2, LT takes the smaller one of two quotients. GT takes the larger one.
    "the wrong one of two limits": (LIMITS, "runtime", "60043560443504818110", "60043560443504818111", "most(uint256,uint256,uint256,uint256)", {"condition"}),
}


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="names-") as tmp:
        tmp = Path(tmp)
        parallel([lambda x=x: accept(DRIVER, "build", x, tmp / x.stem) for x in SOURCES], 2)
        tasks = []
        for name, (source, image, old, new, method, reasons) in CONTROLS.items():
            good, bad = tmp / source.stem, tmp / f"{source.stem}-altered"
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            code = {k: read_hex(good / f"{k}.hex") for k in ("runtime", "creation")}
            need(code[image].count(old) == 1, f"the place for '{name}' is not unique")
            shutil.copytree(good, bad)
            altered = {k: v.replace(old, new) for k, v in code.items()}
            write_image(bad, **altered)
            tasks.append(lambda name=name, source=source, bad=bad, method=method, reasons=reasons:
                         reject(DRIVER, name, "verify", source, bad, "--first", *FAST, reasons=reasons, methods=[method]))
        parallel(tasks, 2)
    print(f"names: {len(SOURCES)} packages verified, {len(CONTROLS)} altered ones rejected")


if __name__ == "__main__":
    main()
