"""Kernel replay of custom errors with cold argument computation and malformed bytes."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from test_auto import ALLOWED, ROOT, WORK, auto, checked_image, creation, generate, parse, sample

# The arithmetic in y-x is safe only on this rejection edge. Eight arguments
# force a two-byte length; the implicit debit still has its own static denial.
WIDE = b"""
contract Requests {
  state left: Nat
  error LimitReached(Nat, address, Nat, Nat, Nat, Nat, Nat, bool)
  external use(x: Nat, y: Nat) {
    require y <= x else LimitReached(y, msg.sender, x, 42, y - x, 7, left, true)
    left -= x
  }
}
"""

SHARED = b"""
contract Capacity {
  state held: Nat
  invariant held <= 256
  error Range(Nat)
  external set(x: Nat) {
    require 0 < x else Range(256 - held)
    require x <= 256 else Range(256 - held)
    held = x
  }
}
"""


def replay(folder, raw, *, change=None):
    folder.mkdir()
    data = parse(raw)
    auto.prepare(folder, raw, data)
    image = checked_image(folder, data)
    for tag in data["errorTags"]:
        # Identical encoders for two call sites occupy one block.
        selector = b"\x63" + tag.to_bytes(4, "big") + b"\x59\x52"
        assert image.runtime.count(selector) == 1
    if change:
        tag, = data["errorTags"]
        selector = tag.to_bytes(4, "big")
        a, b = {
            "selector": (selector, (tag ^ 1).to_bytes(4, "big")),
            "length": (bytes.fromhex("610104601cfd"), bytes.fromhex("610103601cfd")),
            "argument": (bytes.fromhex("602a"), bytes.fromhex("602b")),
        }[change]
        assert image.runtime.count(a) == 1
        image.runtime = image.runtime.replace(a, b)
    # Keep deployment and dispatch consistent with each mutated image.
    boot = dict(slots=list(image.slots), initial=[])
    init = creation(boot, image.slots, image.runtime, reject=image.reject)
    proof = folder / "AutoProof.lean"
    proof.write_text("\n".join(generate(raw, data, image, init)) + "\n")
    check = subprocess.run(["lake", "env", "lean", "--trust=0", str(proof)],
                           cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    report = check.stdout.strip()
    if change:
        goal = "unsolved goals" if change == "argument" else "errorBlock"
        assert check.returncode == 1 and goal in report, report
    else:
        assert check.returncode == 0, report
        assert report.startswith("'FormalEVM.Generated.verified' depends on axioms: ["), report
        assert set(report.split("[")[1].removesuffix("]").split(", ")) <= ALLOWED, report
    print(folder.name, "rejected by Lean" if change else "verified", flush=True)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        replay(base / "wide", WIDE)
        for fault in ("selector", "argument", "length"):
            replay(base / fault, WIDE, change=fault)
        replay(base / "shared", SHARED)
        edited = sample("Booking").replace(b"NoRoom", b"Declined").replace(
            b"address, Nat, Nat", b"Nat, address").replace(
            b"msg.sender, amount, free", b"free, msg.sender")
        replay(base / "edited", edited)
