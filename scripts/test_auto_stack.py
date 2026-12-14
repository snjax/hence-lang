"""Check stack schedules against the literal scalar program, including a wrong SWAP."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, sample, trial


SETTLE = b"""
contract Totals {
  state cached, saved, pending: Nat
  constructor() { saved = 120 pending = 180 }
  invariant saved + pending <= 10000
  external close() {
    cached = saved / 2
    saved += pending
    pending = 0
  }
}
"""


PAIRS = b"""
contract Changes {
  state held: Nat
  external set(x: Nat, y: Nat) {
    require 0 < x
    require x <= 23
    require 0 < y
    require y <= 10
    held = x + y
  }
}
"""

UNARY = PAIRS.replace(b"require 0 < x\n    require x <= 23\n    require 0 < y",
                      b"require x != 0\n    require 0 != y\n    require x <= 23")


def mutate_depth(image):
    # Preserve stack height and valid instruction boundaries. A different
    # live operand changes the debit, so the arithmetic proof must fail.
    arm = bytes.fromhex("920390")
    assert image.runtime.count(arm) == 1
    image.runtime = image.runtime.replace(arm, bytes.fromhex("910390"))


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        edited = sample("Allocation").replace(b"10000", b"12345").replace(b"allocate", b"split")
        image = trial(base / "edited", "Shared remainder", edited)
        assert image.runtime.count(bytes.fromhex("602435")) == 1
        assert image.runtime.count(bytes([0x17,0x60,image.reject,0x57])) == 1
        # The last SSTORE runs directly into the implicit STOP at EOF.
        assert image.runtime.endswith(b"\x55")
        trial(base / "swap", "Incorrect SWAP depth", edited, reject=True, fault=mutate_depth)
        image = trial(base / "early", "Load independent field after a store", SETTLE)
        assert bytes.fromhex("5f55600254") in image.runtime
        image = trial(base / "pairs", "Independent pairs of comparisons", PAIRS)
        assert image.runtime[image.starts[0]:].count(bytes([0x17,0x60,image.reject,0x57])) == 2
        assert image.runtime[image.starts[0]:].count(b"\x80\x15") == 2
        image = trial(base / "unary", "Two nonzero checks feeding OR", UNARY)
        body = image.runtime[image.starts[0]:]
        assert body.count(b"\x15") == 2 and b"\x15\x17" in body
