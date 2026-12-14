"""Creator initialization with arbitrary field order and rejected constructor mutations."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, trial, sample


MIXED = b"""
contract Registry {
  state count: Nat
  state first, second: address
  invariant count <= 7
  constructor() { first = msg.sender count = 7 second = msg.sender }
  external view start() = first
  external view other() = second
  external view value() = count
}
"""


def substitution(init):
    assert init[4:7] == bytes.fromhex("33 5f 55")
    return init[:4] + b"\x30" + init[5:]


def wrong_slot(init):
    assert init[4:7] == bytes.fromhex("33 5f 55")
    return init[:5] + b"\x33" + init[6:]


def exercise(base):
    trial(base/"owner", "Creator has initial authority", sample("Owner"))
    trial(base/"mixed", "Two creator fields and literal", MIXED)
    trial(base/"bound", "Tighter invariant", MIXED.replace(b"<= 7", b"<= 6"),
          reject=True, reason="omega could not prove")
    for label, mutation in (("self", substitution), ("slot", wrong_slot)):
        trial(base/label, "Wrong constructor " + label, sample("Owner"),
              reject=True, reason="false", creation_fault=mutation)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        exercise(Path(tmp))
