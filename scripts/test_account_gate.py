"""Check domain hoisting and the storage-dependent fallback through the independent verifier."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import cell
import verify


def main():
    verify.WORK.mkdir(exist_ok=True)
    source = """contract Award {
  entity Account(owner: address) { score: Nat }
  external view scoreOf(who: Account) = who.score
  external award(points: Nat) {
    let member = Account(msg.sender)
    let n = FORMULA
    member.score = n
    return n
  }
}
"""
    # Both a different arithmetic operation and different names must work.
    # The last formula can also be undefined when points != 0.
    for formula, expected in (
        ("member.score / points + 41", "account-early"),
        ("member.score / points * points", "account-early"),
        ("member.score / points + points / member.score", "account-mixed"),
    ):
        with TemporaryDirectory(dir=verify.WORK) as work:
            bundle = cell.checked(source.replace("FORMULA", formula), Path(work))
            actual = json.loads(bundle["meter.json"])["layout"]
            if actual != expected:
                raise AssertionError(f"{formula}: expected {expected}, got {actual}")


if __name__ == "__main__":
    main()
