"""Texts in answers: a package that verifies, and altered images that must not.

    python3 -B scripts/test_core_text.py

The source is tests/core/small/Labels.hence. The altered code returns a wrong length, or a byte other
than zero behind the end of a text, or a wrong position of a text. A client that reads the answer may
not notice the second one, but it is no encoding of the specified value.
"""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import BEHAVIOR, DRIVER, accept, need, read_hex, reject, write_image

SOURCE = ROOT / "tests/core/small/Labels.hence"
ALPHABET = b"abcdefghijklmnopqrstuvwxyz"
# PUSH1 31, PUSH1 32, MSTORE, PUSH32 of 31 letters and a zero.
ALMOST = bytes.fromhex("601f6020527f") + ALPHABET + b"abcde\0"
CONTROLS = {
    "a length without the last letter": (ALMOST, b"\x60\x1e" + ALMOST[2:], "almost()"),
    "a length beyond the last letter": (ALMOST, b"\x60\x20" + ALMOST[2:], "almost()"),
    "a byte behind the end": (ALMOST, ALMOST[:-1] + b"\1", "almost()"),
    # PUSH1 224, PUSH1 64, MSTORE: the second text of mixed(uint256) follows two words of the first one.
    "a text at a wrong position": (bytes.fromhex("60e0604052"), bytes.fromhex("60c0604052"), "mixed(uint256)"),
}


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="text-") as tmp:
        good = Path(tmp) / "good"
        accept(DRIVER, "build", SOURCE, good)
        for k, (name, (old, new, method)) in enumerate(CONTROLS.items()):
            bad = Path(tmp) / f"bad{k}"
            shutil.copytree(good, bad)
            images = {}
            for image in ("runtime", "creation"):
                code = read_hex(bad / f"{image}.hex")
                need(code.count(old) == 1, f"'{name}' does not alter one place of the {image} code")
                images[image] = code.replace(old, new)
            write_image(bad, **images)
            reject(DRIVER, name, "verify", SOURCE, bad, reasons=BEHAVIOR, methods=[method])
    print("texts: one package verified, " + f"{len(CONTROLS)} altered images rejected")


if __name__ == "__main__":
    main()
