"""Creator-owned Nat fields. Replay creation and runtime with altered initcode controls."""
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
from test_auto import WORK, sample, trial
import verify_auto as check


MIXED = b"""contract Grants {
  entity Member(owner: address) { quotas: Nat used: Nat bonus: Nat }
  state count: Nat
  state admin: address
  invariant count <= 7

  constructor() {
    let creator = Member(msg.sender)
    creator.bonus = 12
    admin = msg.sender
    creator.used = 0
    count = 7
    creator.quotas = 9
  }

  external view quotaOf(who: Member) = who.quotas
  external view usedBy(who: Member) = who.used
  external view bonusOf(who: Member) = who.bonus
}
"""


def change(offset):
    def mutate(init):
        # The immediate, tag, CALLER and ADD all precede this SSTORE.
        pc = init.index(bytes.fromhex("60 01 60 a0 1b 33 01 55"))
        altered = bytearray(init)
        altered[pc + offset] ^= 1
        return bytes(altered)
    return mutate


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        source = check.ROOT / "examples/auto/Issuance.hence"
        package = auto.build(source, base / "issuance")
        check.verify(source, package)
        trial(base / "mixed", "Two nonzero banks, a zero and scalar initializers", MIXED)
        for name, offset in (("amount", -1), ("bank", 1), ("caller", 5), ("address", 6)):
            trial(base / name, "Incorrect creator " + name, sample("Issuance"),
                  reject=True, reason="false", creation_fault=change(offset))


if __name__ == "__main__":
    main()
