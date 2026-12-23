"""The own balance: a package that verifies, and altered images that must not.

    python3 -B scripts/test_core_balance.py

The source is tests/core/small/Till.hence. `self.balance` is the balance at entry, with the payment.
Code that reads it again after a call gets another value, because the called contract may send ether
back. A test that pays an ordinary account does not notice this.
"""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import DRIVER, accept, need, read_hex, reject, write_image

SOURCE = ROOT / "tests/core/small/Till.hence"
CONTROLS = {
    # SWAP1, SUB, PUSH0, SSTORE stores the old balance less the amount. SELFBALANCE, JUMPDEST, PUSH0,
    # SSTORE stores the balance after the call, for the same gas.
    "the balance read after the call": ("90035f55", "475b5f55", "take(address,uint256)"),
    # DUP2, SUB, PUSH0, MSTORE returns the balance without the payment.
    "the payment counted twice": ("81035f52", "81015f52", "put()"),
}


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="balance-") as tmp:
        good = Path(tmp) / "good"
        accept(DRIVER, "build", SOURCE, good)
        for k, (name, (old, new, method)) in enumerate(CONTROLS.items()):
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            bad = Path(tmp) / f"bad{k}"
            shutil.copytree(good, bad)
            images = {}
            for image in ("runtime", "creation"):
                code = read_hex(bad / f"{image}.hex")
                need(code.count(old) == 1, f"'{name}' does not alter one place of the {image} code")
                images[image] = code.replace(old, new)
            write_image(bad, **images)
            reject(DRIVER, name, "verify", SOURCE, bad, reasons={"condition"}, methods=[method])
    print("balance: one package verified, " + f"{len(CONTROLS)} altered images rejected")


if __name__ == "__main__":
    main()
