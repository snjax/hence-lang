"""Division by a number of two words: a package that verifies, and altered ones that must not.

    python3 -B scripts/test_core_division.py

The source is tests/core/small/Share.hence. The code divides in a loop by estimates from below. Each
estimate comes from the leading bits of both numbers, with the divisor's rounded up.
"""
from pathlib import Path
import json
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import DRIVER, FAST, accept, need, read_hex, reject, write_image

SOURCE = ROOT / "tests/core/small/Share.hence"
METHOD = "part(uint256,uint256,uint256,uint256)"
# OR, PUSH1 1, SHR, PUSH1 1, ADD: half of the leading bits, rounded up. With PUSH1 0 the estimate can be
# too large, for rare inputs only.
ROUNDED, SHORT = bytes.fromhex("1760011c600101"), bytes.fromhex("1760011c600001")


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="division-") as tmp:
        good = Path(tmp) / "good"
        accept(DRIVER, "build", SOURCE, good)

        def altered(name):
            return shutil.copytree(good, Path(tmp) / name)

        def hinted(name, **changes):
            folder = altered(name)
            hints = json.loads((folder / "hints.json").read_text())
            loop, = (x for x in hints["loops"] if x.get("solver") == "division")
            need(all(loop[k] != v for k, v in changes.items()), f"'{name}' changes nothing")
            loop.update(changes)
            (folder / "hints.json").write_text(json.dumps(hints))
            return folder

        bad = altered("estimate")
        images = {}
        for image in ("runtime", "creation"):
            code = read_hex(bad / f"{image}.hex")
            need(code.count(ROUNDED) == 1, f"the {image} code does not round one estimate")
            images[image] = code.replace(ROUNDED, SHORT)
        write_image(bad, **images)
        reject(DRIVER, "an estimate from above", "verify", SOURCE, bad, "--first", *FAST, reasons={"condition"}, methods=[METHOD])
        reject(DRIVER, "one round too few", "verify", SOURCE, hinted("rounds", bound=2), "--first", *FAST,
               reasons={"condition"}, methods=[METHOD])
        reject(DRIVER, "an unknown rule", "verify", SOURCE, hinted("rule", solver="long"), reasons={"hints"})
    print("division: one package verified, 3 altered ones rejected")


if __name__ == "__main__":
    main()
